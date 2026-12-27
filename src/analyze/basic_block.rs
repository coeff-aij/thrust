use std::borrow::Cow;
use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;

use num_bigint::BigInt;
use rustc_abi::{FieldIdx, VariantIdx};
use rustc_hir::def::DefKind;
use rustc_index::IndexVec;
use rustc_middle::mir::visit::{MutatingUseContext, NonMutatingUseContext, PlaceContext, Visitor};
use rustc_middle::mir::{
    self, BasicBlock, Body, Local, Operand, Rvalue, StatementKind, TerminatorKind,
};
use rustc_middle::ty::{self as mir_ty, TyCtxt};
use rustc_span::def_id::{DefId, LocalDefId};

use crate::analyze::{self, annot_fn::FormulaFn, reconstruct_slice_indexing, Checks};
use crate::chc;
use crate::chc::debug;
use crate::pretty::PrettyDisplayExt as _;
use crate::refine::{
    array_model_type, ArrayLengthTypes, Assumption, BasicBlockType, BasicBlockTypeParamKind,
    PlaceType, PlaceTypeBuilder, PlaceTypeVar, TempVarIdx, TypeBuilder, Var,
};
use crate::rty::{
    self, ClauseBuilderExt as _, ClauseScope as _, ShiftExistential as _, Subtyping as _,
};

mod drop_point;
mod mutex_guard;
mod trait_object;
mod unanalyzed_call;
mod visitor;

pub use drop_point::{DropPoints, MoveState, MovedOut};

/// Whether a basic block needs a precondition of its own, rather than
/// inheriting its predecessor's outgoing env state.
///
/// This holds for `START_BLOCK` (whose precondition comes from the function
/// signature, not a predecessor) and for every block reached by more than one
/// CFG edge — i.e. join points with multiple predecessors, or multiple edges
/// from a single predecessor (e.g. `SwitchInt` arms that share a target).
///
/// A block with a unique incoming edge can inherit that edge's env state, so it
/// needs no precondition of its own. A block that does need one currently models
/// it with a fresh predicate variable; this is also the set of CFG cutpoints, so
/// it cuts every cycle (a loop header always has in-degree >= 2).
pub fn needs_own_precondition(body: &Body<'_>, bb: BasicBlock) -> bool {
    if bb == mir::START_BLOCK {
        return true;
    }
    let preds = &body.basic_blocks.predecessors()[bb];
    if preds.len() != 1 {
        return true;
    }
    let pred = preds[0];
    let pred_term = body.basic_blocks[pred].terminator();
    pred_term.successors().filter(|s| *s == bb).count() > 1
}

/// Whether every value of the integer type `inner` is also a value of the integer type `outer`.
fn int_ty_includes<'tcx>(
    tcx: TyCtxt<'tcx>,
    outer: mir_ty::Ty<'tcx>,
    inner: mir_ty::Ty<'tcx>,
) -> bool {
    let outer_bits = outer.primitive_size(tcx).bits();
    let inner_bits = inner.primitive_size(tcx).bits();
    match (outer.is_signed(), inner.is_signed()) {
        (true, true) | (false, false) => inner_bits <= outer_bits,
        (true, false) => inner_bits < outer_bits,
        (false, true) => false,
    }
}

/// A marker call carrying a formula function over the live variables it names.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FormulaMarker {
    /// `ghost!`: a value related to the term, which is parameter `0`.
    Ghost,
    /// `choose!`: a value, parameter `0`, that is a witness of the formula.
    Choose,
    /// `proof_assert!`: the formula, checked and then assumed.
    Assert,
    /// `assume!`: the formula, assumed unchecked.
    Assume,
}

impl FormulaMarker {
    /// The first parameter of the formula function that names a live variable: the one after
    /// the value of a ghost term, the first otherwise.
    pub fn first_named_param(self) -> usize {
        match self {
            FormulaMarker::Ghost | FormulaMarker::Choose => 1,
            FormulaMarker::Assert | FormulaMarker::Assume => 0,
        }
    }

    /// Whether the call makes a ghost value, checked to have the array lengths of its type.
    pub fn makes_ghost_value(self) -> bool {
        match self {
            FormulaMarker::Ghost | FormulaMarker::Choose => true,
            FormulaMarker::Assert | FormulaMarker::Assume => false,
        }
    }
}

/// The marker and the formula function a marker call carries, or `None` for any other call. A
/// `for` loop ghost marker takes no formula-function argument: it is a `ghost!` whose term is a
/// formula of `std.rs` (`DefIdCache::for_loop_ghost_formula`) at the marker's generic arguments.
pub fn formula_marker_call<'tcx>(
    ctx: &analyze::Analyzer<'tcx>,
    local_decls: &mir::LocalDecls<'tcx>,
    func: &Operand<'tcx>,
    args: &[rustc_span::source_map::Spanned<Operand<'tcx>>],
) -> Option<(FormulaMarker, LocalDefId, mir_ty::GenericArgsRef<'tcx>)> {
    let (def_id, marker_args) = func.const_fn_def()?;
    if let Some(formula_def_id) = ctx.def_ids().for_loop_ghost_formula(def_id) {
        let formula_def_id = formula_def_id
            .as_local()
            .expect("`for` loop ghost formula must be local");
        return Some((FormulaMarker::Ghost, formula_def_id, marker_args));
    }
    let marker = if Some(def_id) == ctx.def_ids().ghost_marker() {
        FormulaMarker::Ghost
    } else if Some(def_id) == ctx.def_ids().choose_marker() {
        FormulaMarker::Choose
    } else if Some(def_id) == ctx.def_ids().assert_marker() {
        FormulaMarker::Assert
    } else if Some(def_id) == ctx.def_ids().assume_marker() {
        FormulaMarker::Assume
    } else {
        return None;
    };

    let arg_ty = args[0].node.ty(local_decls, ctx.tcx());
    let mir_ty::TyKind::FnDef(formula_def_id, generic_args) = arg_ty.kind() else {
        panic!("marker argument must be a formula function item");
    };
    let formula_def_id = formula_def_id
        .as_local()
        .expect("marker formula function must be local");
    let generic_args = match marker {
        FormulaMarker::Ghost => fill_ghost_value_hole(
            ctx,
            formula_def_id.to_def_id(),
            generic_args,
            marker_args.type_at(1),
        ),
        FormulaMarker::Choose | FormulaMarker::Assert | FormulaMarker::Assume => generic_args,
    };
    Some((marker, formula_def_id, generic_args))
}

/// The values of the live variables a ghost term names, and the types of those variables.
type GhostTermArgs<'tcx> = (
    IndexVec<rty::FunctionParamIdx, rty::RefinedType<Var>>,
    Vec<mir_ty::Ty<'tcx>>,
);

/// The terms, over the variables `V`, for the lengths of arrays that are const parameters
/// ([`rty::ArrayLen::Unknown`]).
type LengthTerms<V> = HashMap<chc::UserQuantifiedVarId, chc::Term<rty::RefinedTypeVar<V>>>;

/// The name of the type parameter of a `ghost!` formula function that stands for a value type the
/// `ghost!` leaves to inference (`thrust_macros::formula_fn_lifting::GHOST_VALUE_HOLE`).
const GHOST_VALUE_HOLE: &str = "__ThrustGhostValue";

/// `generic_args` of the formula function `formula_def_id` of a `ghost!`, with the type parameter
/// standing for a value type left to inference replaced by `value_ty`, the value type of the
/// marker as rustc inferred it: the type `-> value_ty` would have written.
fn fill_ghost_value_hole<'tcx>(
    ctx: &analyze::Analyzer<'tcx>,
    formula_def_id: DefId,
    generic_args: mir_ty::GenericArgsRef<'tcx>,
    value_ty: mir_ty::Ty<'tcx>,
) -> mir_ty::GenericArgsRef<'tcx> {
    let tcx = ctx.tcx();
    let Some(hole) = tcx
        .generics_of(formula_def_id)
        .own_params
        .iter()
        .find(|param| param.name.as_str() == GHOST_VALUE_HOLE)
    else {
        return generic_args;
    };
    let mut args = generic_args.to_vec();
    args[hole.index as usize] = value_ty.into();
    tcx.mk_args(&args)
}

/// The prefix of the name of a type parameter a formula function declares for a closure type its
/// statement (`proof_assert!`, `assume!`) leaves to a local: a `_` in a written parameter type, or a type
/// parameter declared before the closure (`thrust-macros/src/formula_fn_lifting.rs`).
const ELIDED_CLOSURE_LOCAL_PREFIX: &str = "__ThrustClosureOf_";

pub fn is_closure_local_param(param: &mir_ty::GenericParamDef) -> bool {
    param.name.as_str().starts_with(ELIDED_CLOSURE_LOCAL_PREFIX)
}

/// `generic_args` of the formula function `formula_def_id` of a statement (`proof_assert!`,
/// `assume!`) at `scope`, with each type argument the formula leaves to a local taken from that local's type:
/// a closure's type cannot be written, so the marker call gives a placeholder there, and the
/// written type of each parameter is matched against the type of the local it names, as rustc
/// infers the `_` of a Creusot or Verus assertion written in the body.
pub fn resolve_closure_local_args<'tcx>(
    ctx: &analyze::Analyzer<'tcx>,
    body: &mir::Body<'tcx>,
    scope: mir::SourceScope,
    span: rustc_span::Span,
    formula_def_id: LocalDefId,
    generic_args: mir_ty::GenericArgsRef<'tcx>,
) -> mir_ty::GenericArgsRef<'tcx> {
    let tcx = ctx.tcx();
    let def_id = formula_def_id.to_def_id();
    let holes: Vec<&mir_ty::GenericParamDef> = tcx
        .generics_of(def_id)
        .own_params
        .iter()
        .filter(|param| is_closure_local_param(param))
        .collect();
    if holes.is_empty() {
        return generic_args;
    }
    let mut matcher = ClosureLocalMatcher {
        tcx,
        closure_model: ctx.def_ids().closure_model(),
        bound: HashMap::new(),
    };
    let inputs = tcx
        .fn_sig(def_id)
        .instantiate_identity()
        .skip_binder()
        .inputs();
    for (ident, &input) in tcx.fn_arg_idents(def_id).iter().zip(inputs) {
        let Some(var) = *ident else {
            continue;
        };
        if !matcher.has_hole(input) {
            continue;
        }
        let local_ty = closure_local_ty(tcx, body, var, scope).unwrap_or_else(|why| {
            tcx.dcx().span_fatal(
                span,
                format!("`{var}` has a type left to its local (`_` or a type parameter of the formula), but `{var}` is {why}"),
            )
        });
        if let Err(msg) = matcher.match_ty(written_ty(input), local_ty) {
            tcx.dcx()
                .span_fatal(span, format!("in the type of `{var}`: {msg}"));
        }
    }
    let mut args: Vec<mir_ty::GenericArg<'tcx>> = generic_args.to_vec();
    for param in holes {
        let Some(&ty) = matcher.bound.get(&param.index) else {
            tcx.dcx().span_fatal(
                span,
                format!("`{}` occurs in no parameter's type", hole_name(param.name)),
            );
        };
        args[param.index as usize] = ty.into();
    }
    let args = tcx.mk_args(&args);
    check_closure_local_bounds(tcx, body, span, def_id, args);
    args
}

/// Gives the closure behind each `|f: _|` of the formula function `formula_def_id` its function
/// type at the instance `owner` being analyzed, as a call of the closure does: the formula reads
/// that type (`pre!`, `post!`), and in a generic body it exists only once asked for.
/// `generic_args` are those [`resolve_closure_local_args`] gave.
pub fn register_closure_local_types<'tcx>(
    ctx: &mut analyze::Analyzer<'tcx>,
    formula_def_id: LocalDefId,
    generic_args: mir_ty::GenericArgsRef<'tcx>,
    owner: DefId,
) {
    let tcx = ctx.tcx();
    for param in &tcx.generics_of(formula_def_id.to_def_id()).own_params {
        if !is_closure_local_param(param) {
            continue;
        }
        let ty = generic_args.type_at(param.index as usize);
        let mir_ty::TyKind::Closure(closure_def_id, closure_args) = ty.kind() else {
            continue;
        };
        let parent_count = tcx.generics_of(*closure_def_id).parent_count;
        let parent_args = tcx.mk_args(&closure_args[..parent_count]);
        let _ = ctx.def_ty_with_args(*closure_def_id, parent_args, owner);
    }
}

/// The type of the local `var` names in `scope`, or why it names none.
fn closure_local_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mir::Body<'tcx>,
    var: rustc_span::symbol::Ident,
    scope: mir::SourceScope,
) -> Result<mir_ty::Ty<'tcx>, &'static str> {
    let bindings = bindings_in_scope(tcx, body, var, scope);
    let tys: Vec<mir_ty::Ty<'tcx>> = bindings
        .iter()
        .filter_map(|vdi| match &vdi.value {
            mir::VarDebugInfoContents::Place(place) if place.projection.is_empty() => {
                Some(body.local_decls[place.local].ty)
            }
            _ => None,
        })
        .collect();
    if let Some(&ty) = tys.first().filter(|ty| tys.iter().all(|t| t == *ty)) {
        return Ok(ty);
    }
    let is_capture = bindings.iter().any(|vdi| {
        matches!(&vdi.value, mir::VarDebugInfoContents::Place(place) if !place.projection.is_empty())
    });
    if is_capture {
        Err("a variable this closure captures, whose type is not left to it: bind it to a local first")
    } else {
        Err("not one live variable here")
    }
}

/// The type written for a parameter of a formula function, which lowers it to
/// `<T as Model>::Ty`.
fn written_ty(input: mir_ty::Ty<'_>) -> mir_ty::Ty<'_> {
    match input.kind() {
        mir_ty::TyKind::Alias(mir_ty::AliasTyKind::Projection, alias) => alias.self_ty(),
        _ => input,
    }
}

/// The name a type parameter left to a local is written with: `_`, or the declared one.
fn hole_name(name: rustc_span::Symbol) -> String {
    let rest = name
        .as_str()
        .strip_prefix(ELIDED_CLOSURE_LOCAL_PREFIX)
        .unwrap_or_default();
    if rest.starts_with(|c: char| c.is_ascii_digit()) {
        "_".to_owned()
    } else {
        rest.to_owned()
    }
}

/// Rejects a closure that does not meet a bound the formula declares for the type parameter it
/// stands for: rustc checked the formula only at the placeholder, and it is translated at the
/// closure's type.
fn check_closure_local_bounds<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mir::Body<'tcx>,
    span: rustc_span::Span,
    formula_def_id: DefId,
    args: mir_ty::GenericArgsRef<'tcx>,
) {
    use rustc_infer::infer::TyCtxtInferExt as _;
    use rustc_trait_selection::traits::query::evaluate_obligation::InferCtxtExt as _;
    use rustc_trait_selection::traits::{Obligation, ObligationCause};

    let typing_env = mir_ty::TypingEnv::post_analysis(tcx, body.source.def_id());
    let (infcx, param_env) = tcx.infer_ctxt().build_with_typing_env(typing_env);
    for &(clause, _) in tcx.predicates_of(formula_def_id).predicates {
        let self_ty = match clause.kind().skip_binder() {
            mir_ty::ClauseKind::Trait(pred) => pred.self_ty(),
            mir_ty::ClauseKind::Projection(pred) => pred.self_ty(),
            _ => continue,
        };
        let mir_ty::TyKind::Param(hole) = self_ty.kind() else {
            continue;
        };
        if !hole.name.as_str().starts_with(ELIDED_CLOSURE_LOCAL_PREFIX) {
            continue;
        }
        let clause = mir_ty::EarlyBinder::bind(clause).instantiate(tcx, args);
        let obligation = Obligation::new(tcx, ObligationCause::dummy(), param_env, clause);
        if infcx.predicate_must_hold_modulo_regions(&obligation) {
            continue;
        }
        tcx.dcx().span_fatal(
            span,
            format!(
                "`{}` stands for `{}`, which does not meet its bound: `{clause}` does not hold",
                hole_name(hole.name),
                args.type_at(hole.index as usize),
            ),
        );
    }
}

/// Matches a written type against a local's type, binding each type parameter left to the
/// local to the closure type at its position.
struct ClosureLocalMatcher<'tcx> {
    tcx: TyCtxt<'tcx>,
    closure_model: Option<DefId>,
    bound: HashMap<u32, mir_ty::Ty<'tcx>>,
}

impl<'tcx> ClosureLocalMatcher<'tcx> {
    fn hole(&self, ty: mir_ty::Ty<'tcx>) -> Option<mir_ty::ParamTy> {
        match ty.kind() {
            mir_ty::TyKind::Param(param)
                if param.name.as_str().starts_with(ELIDED_CLOSURE_LOCAL_PREFIX) =>
            {
                Some(*param)
            }
            _ => None,
        }
    }

    fn has_hole(&self, ty: mir_ty::Ty<'tcx>) -> bool {
        ty.walk()
            .any(|arg| arg.as_type().is_some_and(|ty| self.hole(ty).is_some()))
    }

    /// Matches `written` against `actual` where `written` has a hole; a part without one is
    /// rustc's to check.
    fn match_ty(
        &mut self,
        written: mir_ty::Ty<'tcx>,
        actual: mir_ty::Ty<'tcx>,
    ) -> Result<(), String> {
        if !self.has_hole(written) {
            return Ok(());
        }
        if let Some(param) = self.hole(written) {
            return self.bind(param, actual);
        }
        use mir_ty::TyKind;
        match (written.kind(), actual.kind()) {
            // A closure written at the top of a type, behind a reference or in a tuple is lowered
            // to its model `Closure<F>`.
            (TyKind::Adt(def, args), _) if Some(def.did()) == self.closure_model => {
                self.match_ty(args.type_at(0), actual)
            }
            (TyKind::Adt(wdef, wargs), TyKind::Adt(adef, aargs)) if wdef == adef => {
                self.match_args(wargs, aargs)
            }
            (TyKind::Ref(_, w, wm), TyKind::Ref(_, a, am)) if wm == am => self.match_ty(*w, *a),
            (TyKind::RawPtr(w, wm), TyKind::RawPtr(a, am)) if wm == am => self.match_ty(*w, *a),
            (TyKind::Array(w, _), TyKind::Array(a, _)) | (TyKind::Slice(w), TyKind::Slice(a)) => {
                self.match_ty(*w, *a)
            }
            (TyKind::Tuple(ws), TyKind::Tuple(as_)) if ws.len() == as_.len() => ws
                .iter()
                .zip(as_.iter())
                .try_for_each(|(w, a)| self.match_ty(w, a)),
            _ => Err(format!(
                "the written type does not have the shape of `{}` there",
                self.tcx.erase_regions(actual)
            )),
        }
    }

    fn match_args(
        &mut self,
        written: mir_ty::GenericArgsRef<'tcx>,
        actual: mir_ty::GenericArgsRef<'tcx>,
    ) -> Result<(), String> {
        for (w, a) in written.iter().zip(actual.iter()) {
            if let (Some(w), Some(a)) = (w.as_type(), a.as_type()) {
                self.match_ty(w, a)?;
            }
        }
        Ok(())
    }

    fn bind(&mut self, param: mir_ty::ParamTy, actual: mir_ty::Ty<'tcx>) -> Result<(), String> {
        let name = hole_name(param.name);
        if !actual.is_closure() {
            return Err(format!(
                "`{name}` stands for a closure's type, but it has the type `{}` there; write that type",
                self.tcx.erase_regions(actual)
            ));
        }
        match self.bound.insert(param.index, actual) {
            Some(previous) if previous != actual => Err(format!(
                "`{name}` stands for two closures' types, `{previous}` and `{actual}`"
            )),
            _ => Ok(()),
        }
    }
}

/// The debug entries of the variables the identifier `name` can stand for in `scope`: those of
/// the innermost enclosing scope that binds it, as Rust's shadowing resolves it.
pub fn bindings_in_scope<'a, 'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &'a mir::Body<'tcx>,
    name: rustc_span::symbol::Ident,
    scope: mir::SourceScope,
) -> Vec<&'a mir::VarDebugInfo<'tcx>> {
    if !body.var_debug_info.iter().any(|vdi| vdi.name == name.name) {
        return Vec::new();
    }
    let idents = binding_idents(tcx, body);
    let mut scope = Some(scope);
    while let Some(current) = scope {
        let bound: Vec<_> = body
            .var_debug_info
            .iter()
            .filter(|vdi| vdi.source_info.scope == current && names_binding(&idents, name, vdi))
            .collect();
        if !bound.is_empty() {
            return bound;
        }
        scope = body.source_scopes[current].parent_scope;
    }
    Vec::new()
}

/// The live variables that `formula_fn`, called in `scope` of `body`, names by its parameters from
/// `first_named_param` on ([`FormulaMarker::first_named_param`]), each with its place.
pub fn places_named<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mir::Body<'tcx>,
    formula_fn: DefId,
    first_named_param: usize,
    scope: mir::SourceScope,
) -> Vec<(rustc_span::symbol::Ident, mir::Place<'tcx>)> {
    let idents = tcx.fn_arg_idents(formula_fn).iter().skip(first_named_param);
    let mut named = Vec::new();
    for ident in idents.flatten() {
        let name = analyze::annot_fn::lifted_param_source_name(*ident);
        for binding in bindings_in_scope(tcx, body, name, scope) {
            if let mir::VarDebugInfoContents::Place(place) = binding.value {
                named.push((name, place));
            }
        }
    }
    named
}

/// The identifiers the patterns of `body`'s typeck root bind, its closures' included, keyed by
/// the span of the pattern and by their own span, with their name: a debug entry carries the
/// pattern's span (`mut $x` in a macro has the macro's context) or, for a capture, the
/// identifier's, while hygiene is the identifier's (`$x` keeps the caller's context).
pub fn binding_idents(
    tcx: TyCtxt<'_>,
    body: &mir::Body<'_>,
) -> HashMap<(rustc_span::Span, rustc_span::Symbol), rustc_span::symbol::Ident> {
    struct Bindings<'tcx> {
        tcx: TyCtxt<'tcx>,
        idents: HashMap<(rustc_span::Span, rustc_span::Symbol), rustc_span::symbol::Ident>,
    }
    impl<'tcx> rustc_hir::intravisit::Visitor<'tcx> for Bindings<'tcx> {
        type NestedFilter = rustc_middle::hir::nested_filter::OnlyBodies;

        fn maybe_tcx(&mut self) -> TyCtxt<'tcx> {
            self.tcx
        }

        fn visit_pat(&mut self, pat: &'tcx rustc_hir::Pat<'tcx>) {
            if let rustc_hir::PatKind::Binding(_, _, ident, _) = pat.kind {
                self.idents.insert((pat.span, ident.name), ident);
                self.idents.insert((ident.span, ident.name), ident);
            }
            rustc_hir::intravisit::walk_pat(self, pat);
        }
    }
    let def_id = body.source.def_id().expect_local();
    let root = tcx.typeck_root_def_id(def_id.to_def_id()).expect_local();
    let mut bindings = Bindings {
        tcx,
        idents: HashMap::new(),
    };
    rustc_hir::intravisit::Visitor::visit_body(&mut bindings, tcx.hir_body_owned_by(root));
    bindings.idents
}

/// The argument local the identifier `name` names ([`names_binding`]).
pub fn function_param_local_of_name<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mir::Body<'tcx>,
    name: rustc_span::symbol::Ident,
) -> Option<Local> {
    let idents = binding_idents(tcx, body);
    let mut found: Option<Local> = None;
    for vdi in &body.var_debug_info {
        tracing::debug!("comparing {name:?} with {vdi:?}...");
        if !names_binding(&idents, name, vdi) {
            tracing::debug!("another name or another hygiene, skip.");
            continue;
        }
        let mir::VarDebugInfoContents::Place(place) = vdi.value else {
            tracing::debug!("place, skip.");
            continue;
        };
        if !place.projection.is_empty() {
            tracing::debug!("empty projection, skip.");
            continue;
        }
        let local = place.local;
        if local.index() == 0 || local.index() > body.arg_count {
            tracing::debug!("not param of local, skip.");
            continue;
        }
        tracing::debug!("found.");
        match found {
            None => found = Some(local),
            Some(prev) if prev == local => {}
            Some(_) => panic!("multiple function arguments share the name `{name}`"),
        }
    }
    found
}

/// Whether the identifier `name` names the variable of `vdi` where both are in scope, as rustc
/// resolves a local: by the name and by the syntax context of the binding identifier's span and
/// of `name`'s, normalized as for `macro_rules!` hygiene, so a variable a `macro_rules!` macro
/// binds is not named from outside it, and one it binds through a `$x` it is passed is named as
/// the caller writes it. The binding identifier is found in `idents` ([`binding_idents`]); a
/// variable no pattern binds is named by no identifier, and neither is one a desugaring binds,
/// which lowering binds after resolution: its pattern or its identifier has a desugared span (the
/// iterator of a `for` loop has the head's span and an identifier with none). That includes a
/// parameter of an `async fn`, rebound with an `Async`-desugared span, which Thrust does not
/// support.
pub fn names_binding(
    idents: &HashMap<(rustc_span::Span, rustc_span::Symbol), rustc_span::symbol::Ident>,
    name: rustc_span::symbol::Ident,
    vdi: &mir::VarDebugInfo<'_>,
) -> bool {
    let Some(binding) = idents.get(&(vdi.source_info.span, vdi.name)) else {
        return false;
    };
    vdi.source_info.span.desugaring_kind().is_none()
        && binding.span.desugaring_kind().is_none()
        && binding.normalize_to_macro_rules() == name.normalize_to_macro_rules()
}

/// The opaque resolution, by forall sort, of each closure type parameter among the types of
/// `local_decls` that drops resolve abstractly ([`analyze::Analyzer::params_resolved_at_drops`]),
/// which a drop of a value holding one assumes of it.
fn param_resolutions<'tcx>(
    ctx: &analyze::Analyzer<'tcx>,
    type_builder: &TypeBuilder<'tcx>,
    local_decls: &IndexVec<Local, mir::LocalDecl<'tcx>>,
) -> HashMap<chc::ForallSortIdx, chc::Pred> {
    let mut resolutions = HashMap::new();
    for param in ctx.params_resolved_at_drops(type_builder, local_decls) {
        let chc::Sort::Forall(idx) = type_builder.build(param.to_ty(ctx.tcx)).ty.to_sort() else {
            continue;
        };
        resolutions
            .entry(idx)
            .or_insert_with(|| type_builder.closure_resolve_pred(param).into());
    }
    resolutions
}

/// Whether `elem` takes an element or a subslice out of a slice or an array by its position, as a
/// slice pattern does.
fn is_slice_pattern_elem(elem: mir::PlaceElem<'_>) -> bool {
    matches!(
        elem,
        mir::PlaceElem::ConstantIndex { .. } | mir::PlaceElem::Subslice { .. }
    )
}

/// Wraps the integer `term` around into the range of the integer type `ty`, as an `as` cast does.
fn wrap_int_term<'tcx, V>(
    tcx: TyCtxt<'tcx>,
    term: chc::Term<V>,
    ty: mir_ty::Ty<'tcx>,
) -> chc::Term<V> {
    let bits = ty.primitive_size(tcx).bits();
    let modulus = BigInt::from(1) << bits;
    if ty.is_signed() {
        let half = BigInt::from(1) << (bits - 1);
        term.add(chc::Term::int(half.clone()))
            .mod_(chc::Term::int(modulus))
            .sub(chc::Term::int(half))
    } else {
        term.mod_(chc::Term::int(modulus))
    }
}

/// The integer result of the bitwise or shift operator `op` on operands of the integer type `ty`,
/// computed on bit-vectors of the type's width: `x op y` is
/// `bv_to_int(bvop(int_to_bv(x), int_to_bv(y)))`. A shift masks its amount to the width, as Rust's
/// `<<` and `>>` do; with overflow checks on, rustc asserts the amount is below the width first.
fn bit_op_term<'tcx, V>(
    tcx: TyCtxt<'tcx>,
    op: mir::BinOp,
    lhs: chc::Term<V>,
    rhs: chc::Term<V>,
    ty: mir_ty::Ty<'tcx>,
) -> chc::Term<V> {
    let width = ty.primitive_size(tcx).bits() as u32;
    let lhs = lhs.int_to_bit_vec(width);
    let rhs = rhs.int_to_bit_vec(width);
    let shift_amount = |rhs: chc::Term<V>| {
        let mask = chc::Term::int(BigInt::from(width - 1)).int_to_bit_vec(width);
        chc::Term::App(chc::Function::BVAND, vec![rhs, mask])
    };
    let bv = match op {
        mir::BinOp::BitAnd => chc::Term::App(chc::Function::BVAND, vec![lhs, rhs]),
        mir::BinOp::BitOr => chc::Term::App(chc::Function::BVOR, vec![lhs, rhs]),
        mir::BinOp::BitXor => chc::Term::App(chc::Function::BVXOR, vec![lhs, rhs]),
        mir::BinOp::Shl => chc::Term::App(chc::Function::BVSHL, vec![lhs, shift_amount(rhs)]),
        mir::BinOp::Shr if ty.is_signed() => {
            chc::Term::App(chc::Function::BVASHR, vec![lhs, shift_amount(rhs)])
        }
        mir::BinOp::Shr => chc::Term::App(chc::Function::BVLSHR, vec![lhs, shift_amount(rhs)]),
        _ => unreachable!("not a bitwise operator: {:?}", op),
    };
    bit_vec_to_int(bv, ty)
}

/// The integer a bit-vector denotes as a value of the integer type `ty`.
fn bit_vec_to_int<'tcx, V>(bv: chc::Term<V>, ty: mir_ty::Ty<'tcx>) -> chc::Term<V> {
    let fun = if ty.is_signed() {
        chc::Function::SBV_TO_INT
    } else {
        chc::Function::UBV_TO_INT
    };
    chc::Term::App(fun, vec![bv])
}

/// Whether the integer `term` lies in the range of the integer type `ty`.
pub(super) fn int_term_in_range<'tcx, V: Clone>(
    tcx: TyCtxt<'tcx>,
    term: chc::Term<V>,
    ty: mir_ty::Ty<'tcx>,
) -> chc::Term<V> {
    let bits = ty.primitive_size(tcx).bits();
    let (min, end) = if ty.is_signed() {
        let half = BigInt::from(1) << (bits - 1);
        (-half.clone(), half)
    } else {
        (BigInt::from(0), BigInt::from(1) << bits)
    };
    term.clone()
        .ge(chc::Term::int(min))
        .and(term.lt(chc::Term::int(end)))
}

/// The variants whose fields the places of a statement or a terminator read, borrow or write, each
/// with the place of the enum value. A drop reads nothing.
struct Downcasts<'tcx> {
    tcx: TyCtxt<'tcx>,
    found: Vec<(mir::Place<'tcx>, VariantIdx)>,
}

impl<'tcx> Visitor<'tcx> for Downcasts<'tcx> {
    fn visit_place(&mut self, place: &mir::Place<'tcx>, context: PlaceContext, _: mir::Location) {
        if context == PlaceContext::MutatingUse(MutatingUseContext::Drop) {
            return;
        }
        for (base, elem) in place.iter_projections() {
            if let mir::PlaceElem::Downcast(_, variant) = elem {
                let downcast = (base.to_place(self.tcx), variant);
                if !self.found.contains(&downcast) {
                    self.found.push(downcast);
                }
            }
        }
    }
}

/// Converts the current env state into a `Refinement<FunctionParamIdx>` to be
/// used as the inherited precondition of a successor block.
///
/// Each [`push`](PrecondCapture::push) records that a function parameter (or the
/// last param's value) equals an env-side [`PlaceType`];
/// [`push_env_state`](PrecondCapture::push_env_state) folds in the env's refined
/// vars and accumulated assumptions; [`finish`](PrecondCapture::finish)
/// existentially closes over the env-side variables and emits the refinement.
///
/// This is the focused successor of the former `UnbindAtoms`, specialized to the
/// only case that still needs it: capturing a predecessor's env into a goto
/// target's precondition.
#[derive(Default)]
struct PrecondCapture {
    existentials: IndexVec<rty::ExistentialVarIdx, chc::Sort>,
    /// What the existentials hold in the block before, for the report.
    names: crate::refine::ExistentialNames,
    body: chc::Body<rty::RefinedTypeVar<Var>>,
    target_equations: Vec<(
        rty::RefinedTypeVar<rty::FunctionParamIdx>,
        chc::Term<rty::RefinedTypeVar<Var>>,
    )>,
}

impl PrecondCapture {
    fn push(&mut self, target: rty::RefinedTypeVar<rty::FunctionParamIdx>, var_ty: PlaceType) {
        self.body.push_conj(
            var_ty
                .formula
                .map_var(|v| v.shift_existential(self.existentials.len()).into()),
        );
        self.target_equations.push((
            target,
            var_ty
                .term
                .map_var(|v| v.shift_existential(self.existentials.len()).into()),
        ));
        self.existentials.extend(var_ty.existentials);
    }

    fn push_env_state(&mut self, env: &analyze::Env) {
        for (var, rty) in env.vars() {
            let base = self.existentials.len();
            self.existentials
                .extend(rty.refinement.existentials.iter().cloned());
            let body = rty.refinement.body.clone().map_var(|v| match v {
                rty::RefinedTypeVar::Value => rty::RefinedTypeVar::Free(var),
                rty::RefinedTypeVar::Free(v) => rty::RefinedTypeVar::Free(v),
                rty::RefinedTypeVar::Existential(ev) => rty::RefinedTypeVar::Existential(ev + base),
            });
            self.body.push_conj(body);
        }
        for (i, assumption) in env.assumptions().iter().enumerate() {
            let base = self.existentials.len();
            self.existentials
                .extend(assumption.existentials.iter().cloned());
            for (ev, name) in env.assumption_names(i).into_iter().flatten() {
                self.names.insert(*ev + base, name.clone());
            }
            let body = assumption.body.clone().map_var(|v| match v {
                PlaceTypeVar::Var(v) => rty::RefinedTypeVar::Free(v),
                PlaceTypeVar::Existential(ev) => rty::RefinedTypeVar::Existential(ev + base),
            });
            self.body.push_conj(body);
        }
    }

    /// The precondition, and what its existentials hold in the block before.
    fn finish(
        mut self,
        env: &analyze::Env,
    ) -> (
        rty::Refinement<rty::FunctionParamIdx>,
        crate::refine::ExistentialNames,
    ) {
        let mut substs = HashMap::new();
        let paths = env.temp_paths();
        for (v, sort) in env.dependencies() {
            let ev = self.existentials.push(sort);
            substs.insert(v, ev);
            if let Some(name) = env.description(v, &paths) {
                self.names.insert(ev, name);
            }
        }

        let map = |v| match v {
            rty::RefinedTypeVar::Value => rty::RefinedTypeVar::Value,
            rty::RefinedTypeVar::Free(v) => rty::RefinedTypeVar::Existential(substs[&v]),
            rty::RefinedTypeVar::Existential(ev) => rty::RefinedTypeVar::Existential(ev),
        };
        let mut body = self.body.map_var(map);
        for (t, term) in self.target_equations {
            body.push_conj(chc::Term::var(t).equal_to(term.map_var(map)));
        }
        (rty::Refinement::new(self.existentials, body), self.names)
    }
}

/// Finds a use of `local` that `uses` accepts.
struct FindUse<F> {
    local: Local,
    found: bool,
    uses: F,
}

impl<'tcx, F: Fn(PlaceContext) -> bool> Visitor<'tcx> for FindUse<F> {
    // The context of the place as a whole: a projection would make it `Projection` for its local,
    // which hides a move out of a part (`let y = *b`).
    fn visit_place(&mut self, place: &mir::Place<'tcx>, context: PlaceContext, _: mir::Location) {
        self.found |= place.local == self.local && (self.uses)(context);
    }
}

/// Whether `context` moves a value out.
fn is_move(context: PlaceContext) -> bool {
    context == PlaceContext::NonMutatingUse(NonMutatingUseContext::Move)
}

/// The type behind any shared references around `ty`.
pub(super) fn peel_shared_refs(mut ty: mir_ty::Ty<'_>) -> mir_ty::Ty<'_> {
    while let mir_ty::TyKind::Ref(_, inner, mir_ty::Mutability::Not) = ty.kind() {
        ty = *inner;
    }
    ty
}

enum ResolvedCallable<'tcx> {
    Concrete(DefId, mir_ty::GenericArgsRef<'tcx>),
    /// A call of a closure type parameter of the function being analyzed.
    Generic(mir_ty::ParamTy),
    /// A trait method whose impl depends on the caller's type parameters.
    Unresolved,
}

/// The value of the condition of a `use_lemma!` branch: `true`.
fn proof_branch_value() -> rty::RefinedType<Var> {
    rty::RefinedType::refined_with_term(rty::Type::bool(), chc::Term::bool(true))
}

/// A call typed by a rule of its own rather than by the callee's type.
enum BuiltinCall {
    BoxNew,
    Forget,
    ManuallyDropNew,
    /// The condition of a `use_lemma!` branch, `true` in the analysis.
    ProofBranch,
}

pub struct Analyzer<'tcx, 'ctx> {
    ctx: &'ctx mut analyze::Analyzer<'tcx>,
    tcx: TyCtxt<'tcx>,

    local_def_id: LocalDefId,
    /// Whether the body is a proof: a lemma or a law's proof. Its contract is assumed of every value
    /// of its parameters' sorts and its body never runs, so nothing that only a run establishes is
    /// assumed there. What an operation has of the values a run reaches is a goal
    /// ([`Self::check_in_proof`]), a drop runs no destructor and resolves only what the body
    /// borrowed ([`Self::drop_local`]), and every path ends in the contract's `ensures` or in the
    /// goal `false`, also where rustc sees that no value goes on. A lemma of Creusot is a logic
    /// function, without drops or machine arithmetic, and Verus resolves no ghost place.
    in_proof: bool,
    analysis_key: analyze::AnalysisKey<'tcx>,
    drop_points: DropPoints,
    /// The variables formulas name in the windows of two-phase borrows.
    window_reads: analyze::two_phase_borrow::WindowReads<'tcx>,
    basic_block: BasicBlock,
    body: Cow<'tcx, Body<'tcx>>,

    type_builder: TypeBuilder<'tcx>,
    env: analyze::Env,
    local_decls: IndexVec<Local, mir::LocalDecl<'tcx>>,
    // TODO: remove this
    prophecy_vars: HashMap<usize, TempVarIdx>,

    /// The typing environment for resolving associated types, layouts and instances in
    /// `body`. `body` may have been instantiated at a caller's generic arguments and still
    /// mention the caller's type parameters (`analyze::local_def::Analyzer::generic_args`),
    /// so this is the owner's env (`analysis_key.owner_fn_id`), not `body`'s own def, which
    /// would lack the caller's where-clauses and fail to normalize such a projection.
    typing_env: mir_ty::TypingEnv<'tcx>,
}

impl<'tcx, 'ctx> Analyzer<'tcx, 'ctx> {
    fn ctx(&self) -> &analyze::Analyzer<'tcx> {
        &*self.ctx
    }

    fn is_defined(&self, local: Local) -> bool {
        self.env.contains_local(local)
    }

    /// The locals that the refinement of an enum's payload of type `payload` may name. A mutable
    /// local is none of them, since its current value may be the final value of a borrow that has
    /// not ended.
    fn scope_without_finals(&self, payload: mir_ty::Ty<'tcx>) -> rty::TemplateBuilder<Var> {
        self.env.scope_of_immutable_locals(|local| {
            let ty = self.local_decls[local].ty;
            !self.type_builder.may_hold_final_value_of(ty, payload)
        })
    }

    fn is_mut_local(&self, local: Local) -> bool {
        self.local_decls[local].mutability.is_mut()
    }

    fn reborrow_visitor<'a>(&'a mut self) -> visitor::ReborrowVisitor<'a, 'tcx, 'ctx> {
        visitor::ReborrowVisitor::new(self)
    }

    fn rust_call_visitor<'a>(&'a mut self) -> visitor::RustCallVisitor<'a, 'tcx, 'ctx> {
        visitor::RustCallVisitor::new(self)
    }

    fn basic_block_ty_with_precondition(&self, bb: BasicBlock) -> &BasicBlockType {
        self.ctx
            .basic_block_ty_with_precondition(self.analysis_key, bb)
    }

    fn bind_local(&mut self, local: Local, rty: rty::RefinedType<Var>) {
        let rty = if self.is_mut_local(local) {
            // elaboration:
            let refinement = rty
                .refinement
                .subst_value_var(|| chc::Term::var(rty::RefinedTypeVar::Value).box_current());
            let ty = rty::PointerType::own(rty.ty).into();
            rty::RefinedType::new(ty, refinement)
        } else {
            rty
        };
        if self.is_mut_local(local) || rty.ty.is_mut() {
            self.env.mut_bind(local, rty);
        } else {
            self.env.immut_bind(local, rty);
        }
    }

    // Function parameters use their own variable indices, separate from Env variables.
    fn relate_fn_sub_type(
        &mut self,
        got: rty::FunctionType,
        expected_args: IndexVec<rty::FunctionParamIdx, rty::RefinedType<Var>>,
        expected_ret: rty::RefinedType<Var>,
    ) -> Vec<chc::Clause> {
        let mut clauses = Vec::new();

        tracing::debug!(
            got = %got.display(),
            expected = %crate::pretty::FunctionType::new(&expected_args, &expected_ret).display(),
            "fn_sub_type"
        );

        let got_ret = subst_singleton_params(*got.ret, &singleton_params(&got.params));
        let mut builder = self.env.build_clause();
        let argument = Checks::Argument.record();
        let cs = self.relate_fn_param_sub_types_with_builder(
            got.params,
            expected_args,
            &mut builder,
            got.abi,
        );
        drop(argument);
        clauses.extend(cs);

        let scope = rty::ScopedBuilder {
            builder,
            enum_defs: Some(&self.ctx.enum_defs),
        };
        let _checks = Checks::CallResult.record();
        clauses.extend(scope.relate_sub_refined_type(&got_ret, &expected_ret));
        clauses
    }

    /// The clauses that a ghost term's value, `term` of the arguments `args` of the types `params`,
    /// has `checks`, the facts of its type `value_ty`, which its value is not assumed to have: the
    /// term's arithmetic is unbounded, and a sequence may stand for an array of any length.
    fn check_ghost_term(
        &mut self,
        params: IndexVec<rty::FunctionParamIdx, rty::RefinedType<rty::FunctionParamIdx>>,
        args: IndexVec<rty::FunctionParamIdx, rty::RefinedType<Var>>,
        value_ty: &rty::Type<rty::Closed>,
        term: rty::Refinement<rty::FunctionParamIdx>,
        checks: rty::Refinement<rty::FunctionParamIdx>,
    ) -> Vec<chc::Clause> {
        let singletons = singleton_params(&params);
        let [term, checks] = [term, checks].map(|refinement| {
            let rty = rty::RefinedType::new(value_ty.clone().vacuous(), refinement);
            subst_singleton_params(rty, &singletons).refinement
        });
        let mut builder = self.env.build_clause();
        let mut clauses = self.relate_fn_param_sub_types_with_builder(
            params,
            args,
            &mut builder,
            rty::FunctionAbi::Rust,
        );
        clauses.extend(rty::fact_check_clauses(
            &mut builder,
            value_ty,
            term,
            checks,
        ));
        clauses
    }

    fn relate_fn_param_sub_types(
        &mut self,
        got_args: IndexVec<rty::FunctionParamIdx, rty::RefinedType<rty::FunctionParamIdx>>,
        expected_args: IndexVec<rty::FunctionParamIdx, rty::RefinedType<Var>>,
    ) -> Vec<chc::Clause> {
        let mut builder = self.env.build_clause();
        self.relate_fn_param_sub_types_with_builder(
            got_args,
            expected_args,
            &mut builder,
            rty::FunctionAbi::Rust,
        )
    }

    fn relate_fn_param_sub_types_with_builder(
        &mut self,
        got_args: IndexVec<rty::FunctionParamIdx, rty::RefinedType<rty::FunctionParamIdx>>,
        expected_args: IndexVec<rty::FunctionParamIdx, rty::RefinedType<Var>>,
        builder: &mut chc::ClauseBuilder,
        abi: rty::FunctionAbi,
    ) -> Vec<chc::Clause> {
        relate_param_sub_types(
            got_args,
            &call_args(expected_args, abi),
            builder,
            Some(&self.ctx.enum_defs),
        )
    }

    /// Asks of `value` what `expected` states, where `value` becomes one of `expected`: from here on
    /// it is known only by that type.
    fn check_enters(&mut self, value: &PlaceType, expected: &rty::RefinedType<Var>) {
        let clauses = self
            .env
            .relate_sub_refined_type(&value.clone().into(), expected);
        self.ctx.extend_clauses(clauses);
    }

    /// [`Self::check_enters`] of an element of an array and the type of the elements. It has the
    /// facts of its type, so what is left to prove is the precondition of a function pointer, of
    /// which the elements' type states none.
    fn check_element(&mut self, elem: &PlaceType, elem_ty: &rty::RefinedType<Var>) {
        let _span = tracing::info_span!("array_element").entered();
        self.check_enters(elem, elem_ty);
    }

    /// `value`, as a value of `ty`.
    ///
    /// The type of `value` states what is known of it: what its parts are, when it is built from
    /// them. The written `Model` of `ty` may state more, a range that an integer in it lacks or the
    /// length of an array for a `Vec`, and every value of `ty` is assumed to have that wherever it is
    /// read. So it is proved here, where the value comes to be a `ty`, before it enters an array, an
    /// enum, a call or a reference. What is behind a `&mut` is written later at the type of the field,
    /// so a value of which the model states more there is an error. A value whose model has another
    /// sort keeps its type, which fits nowhere a `ty` is expected.
    fn as_value_of(&mut self, value: PlaceType, ty: mir_ty::Ty<'tcx>) -> PlaceType {
        let model = self.type_builder.build(ty).ty;
        if value.ty.to_sort() != model.to_sort() {
            return value;
        }
        let from_fields = |types: &TypeBuilder<'tcx>| types.type_from_fields(ty);
        let lengths = self.lengths_to_prove(ty, from_fields);
        let has_facts = rty::has_facts_of(&value.ty.clone().strip_refinement(), &model, None);
        if has_facts && lengths.is_top() {
            return value;
        }
        if self.type_builder.states_more_behind_mut(ty, from_fields) {
            self.tcx.dcx().fatal(format!(
                "a value of `{ty}` in {} is not supported: the `Model` of `{ty}` states more of what \
                 is behind a `&mut` than the type of the field does; give it the model of the field \
                 there, and state the range or the length in a contract",
                self.site(),
            ));
        }
        let mut model = rty::RefinedType::unrefined(model).vacuous();
        model.refinement.push_conj(lengths);
        self.check_enters(&value, &model);
        PlaceType {
            ty: model.ty,
            ..value
        }
    }

    /// The lengths of arrays that the model of `ty` states and `got` does not, to be proved of a
    /// value. One that is a const parameter is the value of the parameter, or any where the body does
    /// not take it.
    fn lengths_to_prove(
        &mut self,
        ty: mir_ty::Ty<'tcx>,
        got: impl FnOnce(&TypeBuilder<'tcx>) -> Option<rty::Type<rty::Closed>>,
    ) -> rty::Refinement<Var> {
        let Some((lengths, unknown)) = self.type_builder.lengths_to_prove(ty, got) else {
            return rty::Refinement::top();
        };
        let values = unknown.into_iter().map(|(ct, var)| {
            let len = self.array_length_var(ct);
            (var, chc::Term::var(rty::RefinedTypeVar::Free(len)))
        });
        with_lengths(lengths.map_free_var(|v| match v {}), &values.collect())
    }

    /// The value of the struct `ty` built from its `fields`: that of the one field that the struct
    /// is in the logic, or the tuple of them.
    fn built_struct(&mut self, ty: mir_ty::Ty<'tcx>, mut fields: Vec<PlaceType>) -> PlaceType {
        let value = match self.type_builder.field_built_from(ty) {
            Some(idx) => fields.swap_remove(idx),
            // elaboration: all fields are boxed
            None => PlaceType::tuple(fields.into_iter().map(PlaceType::boxed).collect()),
        };
        self.as_value_of(value, ty)
    }

    /// Whether a value of `source` may be lent as one of `target`, the type `source` unsized: what is
    /// written at `target` is read at `source` again, unless it is behind a shared reference. So
    /// `target` states all that the model of `source` does, or the types of the fields of `source`
    /// do, whose values stay ones of these types. An array has only its length more than the
    /// slice, which no write changes, and a raw pointer states nothing.
    fn may_be_lent_as(&self, source: mir_ty::Ty<'tcx>, target: mir_ty::Ty<'tcx>) -> bool {
        if source == target || source.is_array() || source.is_raw_ptr() {
            return true;
        }
        if let (Some(pointee), Some(target)) =
            (source.builtin_deref(true), target.builtin_deref(true))
        {
            return source.ref_mutability() == Some(mir_ty::Mutability::Not)
                || self.may_be_lent_as(pointee, target);
        }
        let types = self.type_builder.with_unknown_lengths();
        let (model, lent) = (types.build(source).ty, types.build(target).ty);
        if rty::has_facts_of(&lent, &model, None) {
            return true;
        }
        let field_tys = |ty| analyze::field_tys(self.tcx, self.typing_env, ty);
        let (Some(fields), Some(targets)) = (field_tys(source), field_tys(target)) else {
            return false;
        };
        let mut fields = fields.into_iter().zip(targets);
        if !fields.all(|(field, target)| self.may_be_lent_as(field, target)) {
            return false;
        }
        types
            .type_from_fields(source)
            .filter(|from_fields| from_fields.to_sort() == lent.to_sort())
            .is_some_and(|from_fields| {
                rty::has_facts_of(&lent.with_facts_of(&from_fields), &model, None)
            })
    }

    fn const_enum_ty(
        &mut self,
        ty: mir_ty::Ty<'tcx>,
        variant_idx: rustc_abi::VariantIdx,
        fields: Vec<PlaceType>,
    ) -> PlaceType {
        let mir_ty::TyKind::Adt(def, args) = ty.kind() else {
            panic!("expected an enum type: {:?}", ty);
        };
        let enum_def = self.ctx.get_or_register_enum_def(def.did());
        let args: IndexVec<_, _> = args
            .types()
            .map(|ty| self.type_builder.build(ty).vacuous())
            .collect();
        let sort_args = args.iter().map(|arg| arg.ty.to_sort()).collect();
        let mut builder = PlaceTypeBuilder::default();
        let field_terms = fields
            .into_iter()
            .map(|field| builder.subsume(field.boxed()).1)
            .collect();
        let term = chc::Term::datatype_ctor(
            enum_def.name.clone(),
            sort_args,
            enum_def.variants[variant_idx].name.clone(),
            field_terms,
        );
        let value = builder.build(rty::EnumType::new(enum_def.name, args).into(), term);
        self.as_value_of(value, ty)
    }

    /// The variant of a constant enum of type `ty`. `tag_bits` reads the tag, the scalar at an offset
    /// in the enum, and gives `None` when it is a pointer into an allocation. Such a pointer is not
    /// one of the values that stand for the variants without it, as null does for `None` in an
    /// `Option<&T>`.
    fn const_variant_idx(
        &self,
        ty: mir_ty::Ty<'tcx>,
        layout: &mir_ty::layout::TyAndLayout<'tcx>,
        tag_bits: impl FnOnce(rustc_abi::Size, rustc_abi::Primitive) -> Option<u128>,
    ) -> rustc_abi::VariantIdx {
        use rustc_abi::{TagEncoding, Variants};
        let Variants::Multiple {
            tag,
            tag_encoding,
            tag_field,
            ..
        } = &layout.variants
        else {
            let Variants::Single { index } = &layout.variants else {
                unreachable!("an enum layout is single or multiple: {:?}", ty);
            };
            return *index;
        };
        let size = tag.primitive().size(&self.tcx);
        let bits = tag_bits(layout.fields.offset(tag_field.as_usize()), tag.primitive());
        match tag_encoding {
            TagEncoding::Direct => {
                let bits = bits.expect("a tag that is no field is an integer");
                let (idx, _) = ty
                    .ty_adt_def()
                    .unwrap()
                    .discriminants(self.tcx)
                    .find(|(_, discr)| discr.val & size.unsigned_int_max() == bits)
                    .expect("tag of an enum constant matches no discriminant");
                idx
            }
            TagEncoding::Niche {
                untagged_variant,
                niche_variants,
                niche_start,
            } => {
                let Some(bits) = bits else {
                    return *untagged_variant;
                };
                let relative = bits.wrapping_sub(*niche_start) & size.unsigned_int_max();
                let count =
                    (niche_variants.end().as_u32() - niche_variants.start().as_u32()) as u128;
                if relative <= count {
                    rustc_abi::VariantIdx::from_u32(
                        niche_variants.start().as_u32() + relative as u32,
                    )
                } else {
                    *untagged_variant
                }
            }
        }
    }

    fn const_bytes_ty(&mut self, ty: mir_ty::Ty<'tcx>, bytes: &[u8]) -> PlaceType {
        self.reject_mutex_in_constant(ty);
        let typing_env = self.typing_env;
        let layout = self.tcx.layout_of(typing_env.as_query_input(ty)).unwrap();
        let lcx = mir_ty::layout::LayoutCx::new(self.tcx, typing_env);
        match ty.kind() {
            // A `str` has the null sort, as `rty::Type::String` gives it; its content is not
            // modelled (a string literal term would not have that sort).
            mir_ty::TyKind::Str => {
                PlaceType::with_ty_and_term(rty::Type::string(), chc::Term::null())
            }
            mir_ty::TyKind::Bool => {
                PlaceType::with_ty_and_term(rty::Type::bool(), chc::Term::bool(bytes[0] != 0))
            }
            mir_ty::TyKind::Int(_) | mir_ty::TyKind::Uint(_) | mir_ty::TyKind::Char => {
                let mut int_bytes = [0u8; 16];
                int_bytes[..bytes.len()].copy_from_slice(bytes);
                // TODO: see target endianness
                let bits = u128::from_ne_bytes(int_bytes);
                let size = ty.primitive_size(self.tcx);
                if ty.is_signed() {
                    PlaceType::with_ty_and_term(
                        rty::Type::int_of_width(size.bits() as u32),
                        chc::Term::int(size.sign_extend(bits)),
                    )
                } else if ty.is_char() {
                    // A `char` literal is a scalar value, as every `char` is.
                    PlaceType::with_ty_and_term(rty::Type::char(), chc::Term::int(bits))
                } else {
                    // An unsigned literal is non-negative as written, so it needs no check where
                    // it becomes a value of an unsigned type.
                    PlaceType::with_ty_and_term(
                        rty::Type::uint_of_width(size.bits() as u32),
                        chc::Term::int(bits),
                    )
                }
            }
            mir_ty::TyKind::Tuple(tys) => {
                let mut pts = Vec::new();
                for (i, field_ty) in tys.iter().enumerate() {
                    let field = layout.field(&lcx, i);
                    let start = layout.fields.offset(i).bytes() as usize;
                    let end = start + field.size.bytes() as usize;
                    let pt = self.const_bytes_ty(field_ty, &bytes[start..end]);
                    pts.push(pt.boxed());
                }
                PlaceType::tuple(pts)
            }
            mir_ty::TyKind::Adt(def, args) if def.is_struct() => {
                let mut pts = Vec::new();
                for (i, field_def) in def.all_fields().enumerate() {
                    let field = layout.field(&lcx, i);
                    let start = layout.fields.offset(i).bytes() as usize;
                    let end = start + field.size.bytes() as usize;
                    let field_ty = field_def.ty(self.tcx, args);
                    pts.push(self.const_bytes_ty(field_ty, &bytes[start..end]));
                }
                self.built_struct(ty, pts)
            }
            mir_ty::TyKind::Adt(def, args) if def.is_enum() => {
                let variant_idx = self.const_variant_idx(ty, &layout, |offset, tag| {
                    let size = tag.size(&self.tcx).bytes() as usize;
                    let mut tag_bytes = [0u8; 16];
                    tag_bytes[..size].copy_from_slice(&bytes[offset.bytes() as usize..][..size]);
                    // TODO: see target endianness
                    Some(u128::from_ne_bytes(tag_bytes))
                });
                let variant_layout = layout.for_variant(&lcx, variant_idx);
                let mut pts = Vec::new();
                for (i, field_def) in def.variant(variant_idx).fields.iter().enumerate() {
                    let field = variant_layout.field(&lcx, i);
                    let start = variant_layout.fields.offset(i).bytes() as usize;
                    let end = start + field.size.bytes() as usize;
                    let field_ty = field_def.ty(self.tcx, args);
                    pts.push(self.const_bytes_ty(field_ty, &bytes[start..end]));
                }
                self.const_enum_ty(ty, variant_idx, pts)
            }
            _ => unimplemented!("const bytes ty: {:?}", ty),
        }
    }

    /// The value of type `ty` at `offset` in the constant allocation `alloc`, which may hold
    /// pointers: an array is read element by element, a tuple, struct or enum field by field, and
    /// a shared reference through the pointer the allocation holds there (a promoted `&[&str; N]`
    /// of a panic message is one); an integer or a `bool` is read by [`Self::const_bytes_ty`],
    /// which reads values without pointers, such as a scalar constant's.
    fn const_alloc_ty(
        &mut self,
        alloc: mir::interpret::ConstAllocation<'tcx>,
        offset: rustc_abi::Size,
        ty: mir_ty::Ty<'tcx>,
    ) -> PlaceType {
        self.reject_mutex_in_constant(ty);
        let typing_env = self.typing_env;
        let layout = self.tcx.layout_of(typing_env.as_query_input(ty)).unwrap();
        let lcx = mir_ty::layout::LayoutCx::new(self.tcx, typing_env);
        let bytes_at = |offset: rustc_abi::Size, size: rustc_abi::Size| {
            alloc
                .inner()
                .inspect_with_uninit_and_ptr_outside_interpreter(
                    offset.bytes() as usize..(offset + size).bytes() as usize,
                )
        };
        match ty.kind() {
            // A function item is a closure without captures.
            mir_ty::TyKind::FnDef(def_id, args) => {
                self.reject_ghost_fn_item(*def_id, args);
                PlaceType::with_ty_and_term(rty::Type::unit(), chc::Term::tuple(vec![]))
            }
            mir_ty::TyKind::Closure(_, args) if args.as_closure().upvar_tys().is_empty() => {
                PlaceType::with_ty_and_term(rty::Type::unit(), chc::Term::tuple(vec![]))
            }
            mir_ty::TyKind::Array(elem, len) => {
                let len = len
                    .try_to_target_usize(self.tcx)
                    .expect("array constant of unevaluated length");
                let elem_size = layout.field(&lcx, 0).size;
                let mut builder = PlaceTypeBuilder::default();
                let elem_ty = self.type_builder.build(*elem).vacuous().ty;
                let mut seq = chc::Term::seq_empty(elem_ty.to_sort());
                for i in 0..len {
                    let pty = self.const_alloc_ty(alloc, offset + elem_size * i, *elem);
                    let (_, elem_term) = builder.subsume(pty);
                    seq = seq.seq_concat(elem_term.seq_unit());
                }
                builder.build(
                    array_model_type(elem_ty, Some(rty::ArrayLen::Known(len))),
                    seq,
                )
            }
            mir_ty::TyKind::Tuple(tys) => {
                let pts = tys
                    .iter()
                    .enumerate()
                    .map(|(i, field_ty)| {
                        self.const_alloc_ty(alloc, offset + layout.fields.offset(i), field_ty)
                            .boxed()
                    })
                    .collect();
                PlaceType::tuple(pts)
            }
            mir_ty::TyKind::Adt(def, args) if def.is_struct() => {
                let pts = def
                    .all_fields()
                    .enumerate()
                    .map(|(i, field)| {
                        let field_ty = field.ty(self.tcx, args);
                        self.const_alloc_ty(alloc, offset + layout.fields.offset(i), field_ty)
                    })
                    .collect();
                self.built_struct(ty, pts)
            }
            mir_ty::TyKind::Adt(def, args) if def.is_enum() => {
                let variant_idx = self.const_variant_idx(ty, &layout, |tag_offset, tag| {
                    let range =
                        mir::interpret::alloc_range(offset + tag_offset, tag.size(&self.tcx));
                    let is_pointer = matches!(tag, rustc_abi::Primitive::Pointer(_));
                    let tag = alloc.inner().read_scalar(&self.tcx, range, is_pointer);
                    match tag.expect("the tag of a constant enum") {
                        mir::interpret::Scalar::Int(int) => Some(int.to_bits_unchecked()),
                        mir::interpret::Scalar::Ptr(..) => None,
                    }
                });
                let variant_layout = layout.for_variant(&lcx, variant_idx);
                let pts = def
                    .variant(variant_idx)
                    .fields
                    .iter()
                    .enumerate()
                    .map(|(i, field)| {
                        let field_ty = field.ty(self.tcx, args);
                        let field_offset = offset + variant_layout.fields.offset(i);
                        self.const_alloc_ty(alloc, field_offset, field_ty)
                    })
                    .collect();
                self.const_enum_ty(ty, variant_idx, pts)
            }
            mir_ty::TyKind::Ref(_, pointee, mir::Mutability::Not) => {
                if pointee.is_str() {
                    return self.const_bytes_ty(*pointee, &[]).immut();
                }
                if pointee.is_trait() {
                    self.tcx.dcx().fatal(format!(
                        "a constant holding a trait object (`{ty}` in `{}`) is not supported",
                        self.tcx.def_path_str(self.type_builder.owner_fn_id()),
                    ));
                }
                if !pointee.is_sized(self.tcx, typing_env) {
                    unimplemented!("const reference to an unsized value in a constant: {ty:?}");
                }
                let ptr_size = self.tcx.data_layout.pointer_size();
                let range = mir::interpret::alloc_range(offset, ptr_size);
                let Ok(mir::interpret::Scalar::Ptr(ptr, _)) =
                    alloc.inner().read_scalar(&self.tcx, range, true)
                else {
                    panic!("reference in a constant without provenance");
                };
                let (prov, target_offset) = ptr.prov_and_relative_offset();
                let target = self.const_pointee_alloc(prov.alloc_id());
                self.const_alloc_ty(target, target_offset, *pointee).immut()
            }
            _ => self.const_bytes_ty(ty, bytes_at(offset, layout.size)),
        }
    }

    /// The allocation that a shared reference in a constant points to. A reference to a `static`
    /// reads its initializer's value, which it keeps when it is immutable and has no interior
    /// mutability.
    fn const_pointee_alloc(
        &self,
        alloc_id: mir::interpret::AllocId,
    ) -> mir::interpret::ConstAllocation<'tcx> {
        match self.tcx.global_alloc(alloc_id) {
            mir::interpret::GlobalAlloc::Memory(alloc) => alloc,
            mir::interpret::GlobalAlloc::Static(def_id) => {
                let ty = self.tcx.type_of(def_id).instantiate_identity();
                let typing_env = mir_ty::TypingEnv::fully_monomorphized();
                let keeps_initializer = !self.tcx.is_mutable_static(def_id)
                    && !self.tcx.is_foreign_item(def_id)
                    && !self.tcx.is_thread_local_static(def_id)
                    && ty.is_freeze(self.tcx, typing_env);
                if !keeps_initializer {
                    self.reject_mutex_in_constant(ty);
                    self.tcx.dcx().span_fatal(
                        self.tcx.def_span(def_id),
                        format!(
                            "thrust: reading the static `{}` is not supported: it is mutable, \
                             external, thread-local or has interior mutability",
                            self.tcx.def_path_str(def_id)
                        ),
                    );
                }
                self.tcx
                    .eval_static_initializer(def_id)
                    .expect("initializer of a static")
            }
            global_alloc => unimplemented!("const ptr alloc: {global_alloc:?}"),
        }
    }

    /// The fields of a constant struct or tuple of the value `val`, a scalar or nothing: it is a
    /// scalar only when exactly one field is not zero-sized, which then holds the scalar.
    fn const_fields(
        &mut self,
        val: &mir::ConstValue,
        field_tys: Vec<mir_ty::Ty<'tcx>>,
    ) -> Vec<PlaceType> {
        field_tys
            .into_iter()
            .map(|ty| {
                let layout = self.tcx.layout_of(self.typing_env.as_query_input(ty));
                let val = if layout.unwrap().is_zst() {
                    &mir::ConstValue::ZeroSized
                } else {
                    val
                };
                self.const_value_ty(val, &ty)
            })
            .collect()
    }

    fn const_value_ty(&mut self, val: &mir::ConstValue, ty: &mir_ty::Ty<'tcx>) -> PlaceType {
        if let Some((scalar_ty, term)) = analyze::scalar_const_term(*ty, val) {
            return PlaceType::with_ty_and_term(scalar_ty, term);
        }
        use mir::{interpret::Scalar, ConstValue, Mutability};
        match (ty.kind(), val) {
            (mir_ty::TyKind::Tuple(tys), _) if tys.is_empty() => {
                PlaceType::with_ty_and_term(rty::Type::unit(), chc::Term::tuple(vec![]))
            }
            (mir_ty::TyKind::Closure(_, args), _) if args.as_closure().upvar_tys().is_empty() => {
                PlaceType::with_ty_and_term(rty::Type::unit(), chc::Term::tuple(vec![]))
            }
            (mir_ty::TyKind::FnDef(def_id, args), _) => {
                self.reject_ghost_fn_item(*def_id, args);
                PlaceType::with_ty_and_term(rty::Type::unit(), chc::Term::tuple(vec![]))
            }
            (mir_ty::TyKind::Tuple(tys), ConstValue::Scalar(_) | ConstValue::ZeroSized) => {
                let fields = self.const_fields(val, tys.to_vec());
                PlaceType::tuple(fields.into_iter().map(PlaceType::boxed).collect())
            }
            (mir_ty::TyKind::Adt(def, args), ConstValue::Scalar(_) | ConstValue::ZeroSized)
                if def.is_struct() =>
            {
                let field_tys = def.all_fields().map(|field| field.ty(self.tcx, args));
                let fields = self.const_fields(val, field_tys.collect());
                self.built_struct(*ty, fields)
            }
            (mir_ty::TyKind::Adt(def, _), ConstValue::Scalar(Scalar::Int(int)))
                if def.is_enum() =>
            {
                let bits = int.to_bits_unchecked().to_ne_bytes();
                self.const_bytes_ty(*ty, &bits[..int.size().bytes() as usize])
            }
            (mir_ty::TyKind::Adt(def, _), ConstValue::ZeroSized) if def.is_enum() => {
                self.const_bytes_ty(*ty, &[])
            }
            (
                mir_ty::TyKind::Ref(_, elem, Mutability::Not),
                ConstValue::Scalar(Scalar::Ptr(ptr, _)),
            ) => {
                let (prov, offset) = ptr.prov_and_relative_offset();
                let alloc = self.const_pointee_alloc(prov.alloc_id());
                self.const_alloc_ty(alloc, offset, *elem).immut()
            }
            (
                mir_ty::TyKind::Ref(_, elem, Mutability::Not),
                ConstValue::Slice { alloc_id, meta },
            ) => {
                let end = (*meta).try_into().unwrap();
                let global_alloc = self.tcx.global_alloc(*alloc_id);
                let mir::interpret::GlobalAlloc::Memory(alloc) = global_alloc else {
                    unimplemented!("const slice alloc: {:?}", global_alloc);
                };
                let bytes = alloc
                    .inner()
                    .inspect_with_uninit_and_ptr_outside_interpreter(0..end);
                self.const_bytes_ty(*elem, bytes).immut()
            }
            (_, ConstValue::Indirect { alloc_id, offset }) => {
                let mir::interpret::GlobalAlloc::Memory(alloc) = self.tcx.global_alloc(*alloc_id)
                else {
                    unimplemented!("const indirect alloc: {:?}", alloc_id);
                };
                self.const_alloc_ty(alloc, *offset, *ty)
            }
            _ => unimplemented!("const: {:?}, ty: {:?}", val, ty),
        }
    }

    /// Any value of `mir_ty`, in its range when it is an integer.
    fn unknown_value_ty(&self, value_ty: mir_ty::Ty<'tcx>) -> PlaceType {
        let is_integral = value_ty.is_integral();
        let ty = self.type_builder.build(value_ty).vacuous().ty;
        let mut builder = PlaceTypeBuilder::default();
        let value = builder.push_existential(ty.to_sort());
        let term = chc::Term::var(value.into());
        if is_integral {
            let in_range = int_term_in_range(self.tcx, term.clone(), value_ty);
            builder.push_formula(in_range.equal_to(chc::Term::bool(true)));
        }
        builder.build(ty, term)
    }

    /// A function item that takes ghost const arguments ([`analyze::ghost_const`]) has one more
    /// parameter than the closure type it would be used as, so it cannot be a value yet.
    fn reject_ghost_fn_item(&self, def_id: DefId, args: mir_ty::GenericArgsRef<'tcx>) {
        if analyze::ghost_const::ghost_consts(self.ctx(), def_id).is_empty() {
            return;
        }
        if analyze::selection::is_extracted_block(self.tcx, def_id) {
            self.tcx.dcx().fatal(format!(
                "`block_contract!` in `{}` is not supported yet: the function has a const generic \
                 parameter, which the extracted function of the block would take as an implicit \
                 argument",
                self.tcx.def_path_str(self.type_builder.owner_fn_id()),
            ));
        }
        self.tcx.dcx().fatal(format!(
            "`{}` takes its const generic parameters as implicit arguments, so it cannot be \
             used as a value in `{}` yet; call it, or wrap the call in a closure",
            self.tcx.def_path_str_with_args(def_id, args),
            self.tcx.def_path_str(self.type_builder.owner_fn_id()),
        ));
    }

    /// [`Self::reject_ghost_fn_item`] for the function items the generic arguments of a call
    /// name, which the callee may call as closures.
    fn reject_ghost_fn_items_in(&self, generic_args: mir_ty::GenericArgsRef<'tcx>) {
        for ty in generic_args
            .iter()
            .flat_map(|arg| arg.walk())
            .filter_map(|arg| arg.as_type())
        {
            if let mir_ty::TyKind::FnDef(def_id, args) = ty.kind() {
                self.reject_ghost_fn_item(*def_id, args);
            }
        }
    }

    /// A const parameter of the function being analyzed: its ghost argument when it takes one,
    /// otherwise any value of its type, as the body is checked for every instance.
    fn const_param_ty(&self, ty: mir_ty::Ty<'tcx>, ct: mir_ty::Const<'tcx>) -> PlaceType {
        match analyze::ghost_const::ghost_local(self.ctx(), self.analysis_key, ct) {
            Some(local) => self.place_type(&mir::Place::from(local)),
            None => self.unknown_value_ty(ty),
        }
    }

    fn const_ty(&mut self, const_: &mir::Const<'tcx>) -> PlaceType {
        match const_ {
            mir::Const::Val(val, ty) => self.const_value_ty(val, ty),
            mir::Const::Unevaluated(unevaluated, ty) => {
                // since all constants are immutable in current setup,
                // it should be okay to evaluate them here on-the-fly
                let typing_env = self.typing_env;
                match self
                    .tcx
                    .const_eval_resolve(typing_env, *unevaluated, rustc_span::DUMMY_SP)
                {
                    Ok(val) => self.const_value_ty(&val, ty),
                    // An associated constant at a type parameter (`T::N`) is any value of its
                    // type, as the body is checked for every instance.
                    Err(mir::interpret::ErrorHandled::TooGeneric(_)) => self.unknown_value_ty(*ty),
                    Err(err) => panic!("failed to evaluate constant {unevaluated:?}: {err:?}"),
                }
            }
            // A const parameter is any value of its type, as the body is checked for every
            // instance.
            mir::Const::Ty(ty, ct) if matches!(ct.kind(), mir_ty::ConstKind::Param(_)) => {
                self.const_param_ty(*ty, *ct)
            }
            mir::Const::Ty(ty, _) => {
                let scalar_int = const_
                    .try_to_scalar_int()
                    .expect("type-level const must be a primitive scalar");
                let val = mir::ConstValue::Scalar(mir::interpret::Scalar::Int(scalar_int));
                self.const_value_ty(&val, ty)
            }
        }
    }

    fn operand_type(&mut self, operand: Operand<'tcx>) -> PlaceType {
        let ty = match &operand {
            Operand::Copy(place) | Operand::Move(place) => self.place_type(place),
            Operand::Constant(operand) => self.const_ty(&operand.const_),
        };
        // A function item used as a value (passed on, stored) may be called wherever it goes.
        if let Some((def_id, args)) = operand.const_fn_def() {
            self.record_called_fn(def_id, args);
        }
        tracing::debug!(operand = ?operand, ty = %ty.display(), "operand_type");
        ty
    }

    /// The type and term of a checked integer operation on operands of `ty` whose mathematical
    /// result is `result`.
    ///
    /// See <https://doc.rust-lang.org/nightly/nightly-rustc/rustc_middle/mir/enum.BinOp.html#variant.AddWithOverflow>.
    fn checked_int_op(
        &self,
        result: chc::Term<PlaceTypeVar>,
        ty: mir_ty::Ty<'tcx>,
    ) -> (rty::Type<Var>, chc::Term<PlaceTypeVar>) {
        let overflowed = int_term_in_range(self.tcx, result.clone(), ty).not();
        let wrapped = wrap_int_term(self.tcx, result, ty);
        // elaboration: all fields are boxed
        let tuple_ty = rty::TupleType::new(vec![
            rty::PointerType::own(rty::Type::int()).into(),
            rty::PointerType::own(rty::Type::bool()).into(),
        ]);
        let term = chc::Term::tuple(vec![wrapped.boxed(), overflowed.boxed()]);
        (tuple_ty.into(), term)
    }

    /// Asserts that the bool `term`, over the variables of `builder`, holds where the current
    /// block is reached.
    fn assert_term(&mut self, builder: PlaceTypeBuilder, term: chc::Term<PlaceTypeVar>) {
        let got: rty::RefinedType<Var> = builder.build(rty::Type::bool(), term).into();
        let expected =
            rty::RefinedType::<Var>::refined_with_term(rty::Type::bool(), chc::Term::bool(true));
        let clauses = self.env.relate_sub_refined_type(&got, &expected);
        self.ctx.extend_clauses(clauses);
    }

    /// In a proof, asserts the bool `fact`, over the variables of `builder`, which every run that
    /// reaches the current block has (see [`Self::in_proof`]).
    fn check_in_proof(&mut self, builder: PlaceTypeBuilder, fact: chc::Term<PlaceTypeVar>) {
        if self.in_proof {
            self.assert_term(builder, fact);
        }
    }

    /// In a proof, asserts that each enum value a variant's field is read, borrowed or written of,
    /// in the code that `visit` visits, is of that variant ([`PlaceType::downcast`] assumes it).
    /// rustc tests the variant first, except where the others have no values: `let Ok(n) = r` at
    /// `r: Result<i64, Infallible>`, whose sort has `Err(())`.
    fn check_variants_in_proof(&mut self, visit: impl FnOnce(&mut Downcasts<'tcx>)) {
        if !self.in_proof {
            return;
        }
        let mut downcasts = Downcasts {
            tcx: self.tcx,
            found: Vec::new(),
        };
        visit(&mut downcasts);

        for (enum_place, variant) in downcasts.found {
            // a store that nothing reads ([`Self::analyze_assignment`])
            if !self.is_defined(enum_place.local) {
                continue;
            }
            let is_variant = self
                .place_type(&enum_place)
                .variant_test(variant, &self.ctx.enum_defs);
            let mut builder = PlaceTypeBuilder::default();
            let (_, is_variant) = builder.subsume(is_variant);
            self.assert_term(builder, is_variant);
        }
    }

    /// Asserts `in_range`, that an arithmetic result is one of its type.
    fn assert_in_range(&mut self, builder: &PlaceTypeBuilder, in_range: chc::Term<PlaceTypeVar>) {
        let _checks = Checks::Range.record();
        self.assert_term(builder.clone(), in_range);
    }

    /// Asserts that an arithmetic result of the integer type `ty` stays in the type's range, in
    /// [`rty::IntRange::All`] and in a proof. Without overflow checks the operation is modelled on
    /// unbounded integers, and the range is assumed of its result as of every value of the type;
    /// with them, rustc's own assertion on `AddWithOverflow` and the like does this. The lower
    /// bound of an unsigned result is left to the underflow assertion of a subtraction, which is on
    /// in every mode.
    fn assert_no_overflow(
        &mut self,
        builder: &PlaceTypeBuilder,
        ty: &rty::Type<Var>,
        term: &chc::Term<PlaceTypeVar>,
    ) {
        if rty::check_overflow_mode() != rty::IntRange::All && !self.in_proof {
            return;
        }
        let (signed, width) = match ty {
            rty::Type::Int(width) => (true, *width),
            rty::Type::UInt(width) => (false, *width),
            _ => return,
        };
        let Some((min, end)) = rty::int_range(signed, width) else {
            return;
        };
        let mut no_overflow = term.clone().lt(chc::Term::int(end));
        if signed {
            no_overflow = term.clone().ge(chc::Term::int(min)).and(no_overflow);
        }
        self.assert_in_range(builder, no_overflow);
    }

    fn rvalue_type(&mut self, rvalue: Rvalue<'tcx>) -> PlaceType {
        match rvalue {
            Rvalue::Use(operand) => self.operand_type(operand),
            Rvalue::CopyForDeref(place) => self.place_type(&place),
            Rvalue::UnaryOp(op, operand) => {
                let operand_mir_ty = operand.ty(&self.local_decls, self.tcx);
                let operand_ty = self.operand_type(operand);

                let mut builder = PlaceTypeBuilder::default();
                let (operand_ty, operand_term) = builder.subsume(operand_ty);
                match (&operand_ty, op) {
                    (rty::Type::Bool, mir::UnOp::Not) => {
                        builder.build(rty::Type::Bool, operand_term.not())
                    }
                    (rty::Type::Int(_) | rty::Type::UInt(_), mir::UnOp::Neg) => {
                        let result = operand_term.neg();
                        self.assert_no_overflow(&builder, &operand_ty, &result);
                        builder.build(operand_ty, result)
                    }
                    (rty::Type::Int(_) | rty::Type::UInt(_), mir::UnOp::Not) => {
                        let width = operand_mir_ty.primitive_size(self.tcx).bits() as u32;
                        let bv = chc::Term::App(
                            chc::Function::BVNOT,
                            vec![operand_term.int_to_bit_vec(width)],
                        );
                        let ty = operand_ty.clone();
                        builder.build(ty, bit_vec_to_int(bv, operand_mir_ty))
                    }
                    _ => unimplemented!("ty={}, op={:?}", operand_ty.display(), op),
                }
            }
            Rvalue::BinaryOp(op, operands) => {
                let (lhs, rhs) = *operands;
                let lhs_mir_ty = lhs.ty(&self.local_decls, self.tcx);
                let lhs_ty = self.operand_type(lhs);
                let rhs_ty = self.operand_type(rhs);

                let mut builder = PlaceTypeBuilder::default();
                let (lhs_ty, lhs_term) = builder.subsume(lhs_ty);
                let (_rhs_ty, rhs_term) = builder.subsume(rhs_ty);
                match (&lhs_ty, op) {
                    (rty::Type::Int(_) | rty::Type::UInt(_), mir::BinOp::Add) => {
                        let result = lhs_term.add(rhs_term);
                        self.assert_no_overflow(&builder, &lhs_ty, &result);
                        builder.build(lhs_ty, result)
                    }
                    (rty::Type::Int(_) | rty::Type::UInt(_), mir::BinOp::Sub) => {
                        let result = lhs_term.sub(rhs_term);
                        // An unsigned difference only goes below the range, which the underflow
                        // assertion covers in every mode; a signed one goes out on either side.
                        if !lhs_mir_ty.is_signed() {
                            let no_underflow = result.clone().ge(chc::Term::int(0));
                            // With overflow checks on, rustc asserts that `SubWithOverflow` did
                            // not overflow; without them the subtraction is unbounded, and this
                            // is the same assertion on the lower bound, so that no negative
                            // `UInt` is produced, as Flux requires of unsigned subtraction.
                            self.assert_in_range(&builder, no_underflow);
                        } else {
                            self.assert_no_overflow(&builder, &lhs_ty, &result);
                        }
                        builder.build(lhs_ty, result)
                    }
                    (rty::Type::Int(_) | rty::Type::UInt(_), mir::BinOp::Mul) => {
                        let result = lhs_term.mul(rhs_term);
                        self.assert_no_overflow(&builder, &lhs_ty, &result);
                        builder.build(lhs_ty, result)
                    }
                    (rty::Type::Int(_) | rty::Type::UInt(_), mir::BinOp::Div) => {
                        builder.build(lhs_ty, lhs_term.div_trunc(rhs_term))
                    }
                    (rty::Type::Int(_) | rty::Type::UInt(_), mir::BinOp::Rem) => {
                        builder.build(lhs_ty, lhs_term.rem_trunc(rhs_term))
                    }
                    // On `bool` these are the non-short-circuiting connectives, and rustc
                    // builds the overflow guard of `/` and `%` out of one of them. On integers
                    // they are bitwise.
                    (rty::Type::Bool, mir::BinOp::BitAnd) => {
                        builder.build(rty::Type::Bool, lhs_term.and(rhs_term))
                    }
                    (rty::Type::Bool, mir::BinOp::BitOr) => {
                        builder.build(rty::Type::Bool, lhs_term.or(rhs_term))
                    }
                    (
                        rty::Type::Int(_) | rty::Type::UInt(_),
                        mir::BinOp::BitAnd
                        | mir::BinOp::BitOr
                        | mir::BinOp::BitXor
                        | mir::BinOp::Shl
                        | mir::BinOp::Shr,
                    ) => {
                        let term = bit_op_term(self.tcx, op, lhs_term, rhs_term, lhs_mir_ty);
                        builder.build(lhs_ty, term)
                    }
                    (rty::Type::Int(_) | rty::Type::UInt(_), mir::BinOp::AddWithOverflow) => {
                        let (ty, term) = self.checked_int_op(lhs_term.add(rhs_term), lhs_mir_ty);
                        builder.build(ty, term)
                    }
                    (rty::Type::Int(_) | rty::Type::UInt(_), mir::BinOp::SubWithOverflow) => {
                        let (ty, term) = self.checked_int_op(lhs_term.sub(rhs_term), lhs_mir_ty);
                        builder.build(ty, term)
                    }
                    (rty::Type::Int(_) | rty::Type::UInt(_), mir::BinOp::MulWithOverflow) => {
                        let (ty, term) = self.checked_int_op(lhs_term.mul(rhs_term), lhs_mir_ty);
                        builder.build(ty, term)
                    }
                    (
                        rty::Type::Int(_) | rty::Type::UInt(_) | rty::Type::Char | rty::Type::Bool,
                        mir::BinOp::Ge,
                    ) => builder.build(rty::Type::Bool, lhs_term.ge(rhs_term)),
                    (
                        rty::Type::Int(_) | rty::Type::UInt(_) | rty::Type::Char | rty::Type::Bool,
                        mir::BinOp::Gt,
                    ) => builder.build(rty::Type::Bool, lhs_term.gt(rhs_term)),
                    (
                        rty::Type::Int(_) | rty::Type::UInt(_) | rty::Type::Char | rty::Type::Bool,
                        mir::BinOp::Le,
                    ) => builder.build(rty::Type::Bool, lhs_term.le(rhs_term)),
                    (
                        rty::Type::Int(_) | rty::Type::UInt(_) | rty::Type::Char | rty::Type::Bool,
                        mir::BinOp::Lt,
                    ) => builder.build(rty::Type::Bool, lhs_term.lt(rhs_term)),
                    (
                        rty::Type::Int(_) | rty::Type::UInt(_) | rty::Type::Char | rty::Type::Bool,
                        mir::BinOp::Eq,
                    ) => builder.build(rty::Type::Bool, lhs_term.eq(rhs_term)),
                    (
                        rty::Type::Int(_) | rty::Type::UInt(_) | rty::Type::Char | rty::Type::Bool,
                        mir::BinOp::Ne,
                    ) => builder.build(rty::Type::Bool, lhs_term.ne(rhs_term)),
                    _ => unimplemented!("ty={}, op={:?}", lhs_ty.display(), op),
                }
            }
            Rvalue::Ref(_, mir::BorrowKind::Shared, place) => {
                let ty = self.place_type(&place);

                let mut builder = PlaceTypeBuilder::default();
                let (ty, term) = builder.subsume(ty);
                builder.build(rty::PointerType::immut_to(ty).into(), chc::Term::box_(term))
            }
            Rvalue::Aggregate(kind, fields) => {
                match *kind {
                    mir::AggregateKind::Array(mir_elem_ty) => {
                        // TODO: Stop embedding knowledge of `<[T; N] as Model>::Ty` in the analyzer
                        let mut builder = PlaceTypeBuilder::default();
                        let elem_ty = self.type_builder.build(mir_elem_ty).vacuous();
                        let mut seq = chc::Term::seq_empty(elem_ty.ty.to_sort());
                        for field in fields.iter() {
                            let pty = self.operand_type(field.clone());
                            self.check_element(&pty, &elem_ty);
                            let (_, elem_term) = builder.subsume(pty);
                            seq = seq.seq_concat(elem_term.seq_unit());
                        }
                        let len = fields.len() as u64;
                        builder.build(
                            array_model_type(elem_ty.ty, Some(rty::ArrayLen::Known(len))),
                            seq,
                        )
                    }
                    mir::AggregateKind::Adt(did, variant_idx, args, _, _)
                        if self.tcx.def_kind(did) == DefKind::Enum =>
                    {
                        // elaboration: all fields are boxed
                        let field_tys: Vec<_> = fields
                            .into_iter()
                            .map(|operand| self.operand_type(operand).boxed())
                            .collect();

                        let enum_def = self.ctx.get_or_register_enum_def(did);
                        let variant_def = &enum_def.variants[variant_idx];
                        let variant_rtys = variant_def
                            .field_tys
                            .clone()
                            .into_iter()
                            .map(|rty| rty.vacuous());

                        let rty_args: IndexVec<_, _> = args
                            .types()
                            .map(|ty| {
                                let scope = self.scope_without_finals(ty);
                                self.type_builder
                                    .for_template(&mut self.ctx)
                                    .with_scope(scope)
                                    .build_enum_arg(ty)
                            })
                            .collect();
                        for (field_pty, mut variant_rty) in
                            field_tys.clone().into_iter().zip(variant_rtys)
                        {
                            variant_rty.instantiate_ty_params(rty_args.clone());
                            self.check_enters(&field_pty, &variant_rty.boxed());
                        }

                        let sort_args: Vec<_> =
                            rty_args.iter().map(|rty| rty.ty.to_sort()).collect();
                        let ty = rty::EnumType::new(enum_def.name.clone(), rty_args).into();

                        let mut builder = PlaceTypeBuilder::default();
                        let mut field_terms = Vec::new();
                        for field_ty in field_tys {
                            let (_, field_term) = builder.subsume(field_ty);
                            field_terms.push(field_term);
                        }
                        let value = builder.build(
                            ty,
                            chc::Term::datatype_ctor(
                                enum_def.name,
                                sort_args,
                                variant_def.name.clone(),
                                field_terms,
                            ),
                        );
                        let adt_ty = mir_ty::Ty::new_adt(self.tcx, self.tcx.adt_def(did), args);
                        self.as_value_of(value, adt_ty)
                    }
                    mir::AggregateKind::Adt(did, _, args, _, _) => {
                        let adt_ty = mir_ty::Ty::new_adt(self.tcx, self.tcx.adt_def(did), args);
                        let fields = fields
                            .into_iter()
                            .map(|operand| self.operand_type(operand))
                            .collect();
                        self.built_struct(adt_ty, fields)
                    }
                    mir::AggregateKind::Tuple | mir::AggregateKind::Closure { .. } => {
                        // A closure created here may be called wherever it is passed.
                        if let mir::AggregateKind::Closure(closure_def_id, _) = *kind {
                            self.ctx
                                .called_fns()
                                .record(self.local_def_id, closure_def_id);
                        }
                        // elaboration: all fields are boxed
                        let field_tys: Vec<_> = fields
                            .into_iter()
                            .map(|operand| self.operand_type(operand).boxed())
                            .collect();
                        let ty = PlaceType::tuple(field_tys);
                        if let mir::AggregateKind::Closure(def_id, args) = *kind {
                            self.check_closure_captures(def_id, args, &ty);
                        }
                        ty
                    }
                    _ => unimplemented!("aggregate kind: {:?}", kind),
                }
            }
            Rvalue::Repeat(operand, count) => {
                // TODO: Stop embedding knowledge of `<[T; N] as Model>::Ty` in the analyzer
                let count = count
                    .try_to_target_usize(self.tcx)
                    .expect("array repeat count must be a known constant");
                let mir_elem_ty = operand.ty(&self.body.local_decls, self.tcx);
                let elem_ty = self.type_builder.build(mir_elem_ty).vacuous();
                let elem = self.operand_type(operand);
                self.check_element(&elem, &elem_ty);
                let mut builder = PlaceTypeBuilder::default();
                let (_, elem_term) = builder.subsume(elem);
                let mut seq = chc::Term::seq_empty(elem_ty.ty.to_sort());
                for _ in 0..count {
                    seq = seq.seq_concat(elem_term.clone().seq_unit());
                }
                builder.build(
                    array_model_type(elem_ty.ty, Some(rty::ArrayLen::Known(count))),
                    seq,
                )
            }
            Rvalue::Cast(kind, operand, ty) => self.cast_type(kind, operand, ty),
            Rvalue::Discriminant(place) => {
                // The discriminant is one the enum declares, so it is in the range of its type,
                // which is assumed without an obligation.
                let discr_mir_ty = place
                    .ty(&self.local_decls, self.tcx)
                    .ty
                    .discriminant_ty(self.tcx);
                let width = discr_mir_ty.primitive_size(self.tcx).bits() as u32;
                let discr_ty = if discr_mir_ty.is_signed() {
                    rty::Type::int_of_width(width)
                } else {
                    rty::Type::uint_of_width(width)
                };
                let place = self.elaborate_place(&place);
                let ty = self.env.place_type(place);
                let sym = ty
                    .ty
                    .as_enum()
                    .expect("discriminant of non-enum")
                    .symbol
                    .clone();

                let mut builder = PlaceTypeBuilder::default();
                let (_, term) = builder.subsume(ty);
                builder.build(discr_ty, chc::Term::datatype_discr(sym, term))
            }
            Rvalue::Len(place) => {
                // The length of a slice or an array is that of the sequence that models it, as
                // the specification of `<[T]>::len` says; it is in the range of `usize`.
                let usize_ty = self.type_builder.build(self.tcx.types.usize).vacuous().ty;
                let mut builder = PlaceTypeBuilder::default();
                let (_, term) = builder.subsume(self.place_type(&place));
                builder.build(usize_ty, term.seq_len())
            }
            _ => unimplemented!(
                "rvalue={:?} ({:?})",
                rvalue,
                std::mem::discriminant(&rvalue)
            ),
        }
    }

    /// The type and term of `operand` cast to `ty`. Every kind of cast is listed, so that none is
    /// taken without a decision on the contracts it hands out: a function item made a function
    /// pointer takes the contract that covers it, and a value or a trait object made another trait
    /// object takes the trait's (`extern_spec::ContractRead`).
    fn cast_type(
        &mut self,
        kind: mir::CastKind,
        operand: Operand<'tcx>,
        ty: mir_ty::Ty<'tcx>,
    ) -> PlaceType {
        use mir_ty::adjustment::PointerCoercion;

        match kind {
            mir::CastKind::PointerCoercion(PointerCoercion::ReifyFnPointer, _) => {
                let func_ty = match operand.const_fn_def() {
                    Some((def_id, args)) => {
                        self.reject_ghost_fn_item(def_id, args);
                        self.record_called_fn(def_id, args);
                        self.callable_ty(def_id, args)
                    }
                    None => unreachable!("rejected by `reject_unsupported_fn_pointer_cast`"),
                };
                PlaceType::with_ty_and_term(func_ty.vacuous(), chc::Term::null())
            }
            mir::CastKind::PointerCoercion(PointerCoercion::Unsize, _) => {
                self.unsize_type(operand, ty)
            }
            // `unsafe` is not part of the refinement type of a function pointer.
            mir::CastKind::PointerCoercion(PointerCoercion::UnsafeFnPointer, _) => {
                self.operand_type(operand)
            }
            mir::CastKind::IntToInt => self.int_cast_type(operand, ty),
            mir::CastKind::PointerCoercion(
                PointerCoercion::ClosureFnPointer(_)
                | PointerCoercion::MutToConstPointer
                | PointerCoercion::ArrayToPointer,
                _,
            )
            | mir::CastKind::PointerExposeProvenance
            | mir::CastKind::PointerWithExposedProvenance
            | mir::CastKind::FloatToInt
            | mir::CastKind::FloatToFloat
            | mir::CastKind::IntToFloat
            | mir::CastKind::PtrToPtr
            | mir::CastKind::FnPtrToPtr
            | mir::CastKind::Transmute => self.tcx.dcx().fatal(format!(
                "a cast from `{}` to `{ty}` ({kind:?}) in `{}` is not supported",
                operand.ty(&self.local_decls, self.tcx),
                self.tcx.def_path_str(self.type_builder.owner_fn_id()),
            )),
        }
    }

    /// The type and term of `operand` unsized to `ty`: a trait object, or a value of the model of `ty`.
    fn unsize_type(&mut self, operand: Operand<'tcx>, ty: mir_ty::Ty<'tcx>) -> PlaceType {
        if let Some(dyn_ty) = trait_object::dyn_pointee(ty) {
            return self.unsize_to_dyn(operand, ty, dyn_ty);
        }
        let source_ty = operand.ty(&self.local_decls, self.tcx);
        self.check_other_unsize(source_ty, ty);
        if !self.may_be_lent_as(source_ty, ty) {
            self.tcx.dcx().fatal(format!(
                "a coercion from `{source_ty}` to `{ty}` in {} is not supported: the `Model` of the \
                 first states what that of the second does not",
                self.site(),
            ));
        }
        let source = self.type_builder.build(source_ty).ty;
        let expected = self.type_builder.build(ty).ty;
        let value = self.operand_type(operand);
        // The type of a value says more than its model does when it holds a function pointer with a
        // precondition.
        let from_source = |types: &TypeBuilder<'tcx>| Some(types.build(source_ty).ty);
        let lengths = self.lengths_to_prove(ty, from_source);
        let has_model = lengths.is_top()
            && value.ty == source.clone().vacuous()
            && source.to_sort() == expected.to_sort()
            && rty::has_facts_of(&source, &expected, None);
        let mut expected = rty::RefinedType::unrefined(expected).vacuous();
        if !has_model {
            if self.type_builder.states_more_behind_mut(ty, from_source) {
                self.tcx.dcx().fatal(format!(
                    "a coercion from `{source_ty}` to `{ty}` in {} is not supported: the `Model` of \
                     the second states more of what is behind a `&mut` than that of the first",
                    self.site(),
                ));
            }
            expected.refinement.push_conj(lengths);
            self.check_enters(&value, &expected);
        }
        let unsized_value = PlaceType {
            ty: expected.ty,
            ..value
        };
        self.with_unsized_array_len(unsized_value, source_ty)
    }

    /// The type and term of the integer, `bool` or `char` `operand` cast to `ty`.
    fn int_cast_type(&mut self, operand: Operand<'tcx>, ty: mir_ty::Ty<'tcx>) -> PlaceType {
        let op_ty = operand.ty(&self.body.local_decls, self.tcx);
        let target_ty = self.type_builder.build(ty).vacuous().ty;
        if op_ty.is_bool() && ty.is_integral() {
            let mut builder = PlaceTypeBuilder::default();
            let (_, op_term) = builder.subsume(self.operand_type(operand));
            let term = chc::Term::ite(op_term, chc::Term::int(1), chc::Term::int(0));
            return builder.build(target_ty, term);
        }
        let is_int = |ty: mir_ty::Ty<'tcx>| ty.is_integral() || ty.is_char();
        if !is_int(op_ty) || !is_int(ty) {
            unimplemented!("int cast: {:?} -> {:?}", op_ty, ty);
        }
        // A `char` is its code point. The only cast to it is from `u8`, whose values are
        // scalar values; the result keeps the operand's term, of which that is assumed, as
        // of every `char` (`rty::Type::Char`): without `THRUST_CHECK_OVERFLOW` the operand's
        // own upper bound is not.
        if ty.is_char() {
            let mut builder = PlaceTypeBuilder::default();
            let (_, op_term) = builder.subsume(self.operand_type(operand));
            let is_char = rty::char_code_point_term(op_term.clone());
            self.check_in_proof(builder.clone(), is_char);
            builder.push_formula(rty::char_code_point_formula(op_term.clone()));
            return builder.build(target_ty, op_term);
        }
        // The result has the target's type, so that the operations on it are typed and
        // checked at the target's width: a widening keeps the operand's term, which is in
        // the target's range, and a narrowing wraps it into that range.
        let mut op_pty = self.operand_type(operand);
        if int_ty_includes(self.tcx, ty, op_ty) {
            op_pty.ty = target_ty;
            op_pty
        } else {
            let mut builder = PlaceTypeBuilder::default();
            let (_, op_term) = builder.subsume(op_pty);
            builder.build(target_ty, wrap_int_term(self.tcx, op_term, ty))
        }
    }

    fn rvalue_refined_type(&mut self, rvalue: Rvalue<'tcx>) -> rty::RefinedType<Var> {
        let ty = self.rvalue_type(rvalue);

        // TODO: should we cover "is_singleton" ness in relate_* methods or here?
        if !ty.ty.to_sort().is_singleton() {
            return ty.into();
        }

        rty::RefinedType::unrefined(ty.ty)
    }

    fn type_rvalue(&mut self, rvalue: Rvalue<'tcx>, expected: &rty::RefinedType<Var>) {
        let got = self.rvalue_refined_type(rvalue);
        let clauses = self.env.relate_sub_refined_type(&got, expected);
        self.ctx.extend_clauses(clauses);
    }

    fn operand_refined_type(&mut self, operand: Operand<'tcx>) -> rty::RefinedType<Var> {
        self.rvalue_refined_type(Rvalue::Use(operand))
    }

    fn type_operand(&mut self, operand: Operand<'tcx>, expected: &rty::RefinedType<Var>) {
        self.type_rvalue(Rvalue::Use(operand), expected);
    }

    fn type_return(
        &mut self,
        expected_fn: &rty::FunctionType,
        outer_fn_param_vars: &BTreeMap<rty::FunctionParamIdx, Var>,
    ) {
        let _checks = Checks::Return.record();
        let mut builder = self.env.build_clause();
        let mut clauses = Vec::new();

        // Iterated to introduce clause variables, so the map is ordered by parameter
        // index to keep the numbering of the emitted variables stable.
        for (&param_idx, &param_var) in outer_fn_param_vars {
            let sort = expected_fn.params[param_idx].ty.to_sort();
            if sort.is_singleton() {
                continue;
            }
            let tv_param_idx = builder.add_mapped_var(param_idx, sort.clone());
            builder.add_environment_origin(
                debug::origin::Entry::parameter(param_idx, &sort)
                    .var_mapping(param_idx, tv_param_idx),
            );
            let tv_param_var = builder.mapped_var(param_var);
            let assumption = rty::Formula::from(
                chc::Term::var(tv_param_idx).equal_to(chc::Term::var(tv_param_var)),
            );
            let assumption_origin = debug::origin::Entry::assumption(&assumption);
            builder.add_environment(assumption.body, assumption_origin);
        }

        let ret_rty = self.operand_refined_type(Operand::Move(mir::RETURN_PLACE.into()));

        let scope = rty::ScopedBuilder {
            builder,
            enum_defs: Some(&self.ctx.enum_defs),
        };
        clauses.extend(scope.relate_sub_refined_type(&ret_rty, &expected_fn.ret));

        self.ctx.extend_clauses(clauses);
    }

    fn type_goto(
        &mut self,
        bb: BasicBlock,
        outer_fn_param_vars: &BTreeMap<rty::FunctionParamIdx, Var>,
    ) {
        let _checks = Checks::Jump(bb).record();
        if !needs_own_precondition(&self.body, bb) {
            self.install_inherited_bb_ty(bb, outer_fn_param_vars);
            return;
        }
        let bty = self.basic_block_ty_with_precondition(bb);
        let expected_args: IndexVec<_, _> = bty
            .as_ref()
            .params
            .iter_enumerated()
            .map(|(param_idx, rty)| {
                match bty.param_kind(param_idx) {
                    // A local that holds no value on this edge, live only for a drop that its
                    // drop flag skips, is passed as any value.
                    BasicBlockTypeParamKind::Local(arg_local, _)
                        if !self.env.contains_local(arg_local) =>
                    {
                        rty::RefinedType::unrefined(rty.ty.clone().assert_closed().vacuous())
                    }
                    BasicBlockTypeParamKind::Local(arg_local, _) => {
                        let arg_local_ty = self.env.local_type(arg_local);
                        // TODO: should we cover "is_singleton" ness in relate_* methods or here?
                        if !rty.ty.to_sort().is_singleton() {
                            arg_local_ty.into()
                        } else {
                            rty::RefinedType::unrefined(arg_local_ty.ty)
                        }
                    }
                    BasicBlockTypeParamKind::OuterFnParam(outer_idx) => {
                        let outer_fn_param_var = outer_fn_param_vars[&outer_idx];
                        self.env.var_type(outer_fn_param_var).into()
                    }
                    BasicBlockTypeParamKind::Captured => unreachable!(),
                    BasicBlockTypeParamKind::Synthetic => {
                        rty::RefinedType::unrefined(rty.ty.clone().assert_closed().vacuous())
                    }
                }
            })
            .collect();
        if !self.ctx.basic_block_has_param_types(self.analysis_key, bb) {
            let projections = self.basic_block_var_projections(bty, outer_fn_param_vars);
            let types = bty
                .as_ref()
                .params
                .iter()
                .zip(&expected_args)
                .map(|(param, arg)| {
                    let mut ty = param.ty.clone();
                    ty.inherit_pointer_types(arg.ty.clone(), &mut |var| projections[&var].clone());
                    ty
                })
                .collect();
            self.ctx
                .inherit_basic_block_param_types(self.analysis_key, bb, types);
        }
        let bty = self.basic_block_ty_with_precondition(bb);
        let clauses = self.relate_fn_param_sub_types(bty.as_ref().params.clone(), expected_args);
        self.ctx.extend_clauses(clauses);
    }

    fn basic_block_var_projections(
        &self,
        bty: &BasicBlockType,
        outer_fn_param_vars: &BTreeMap<rty::FunctionParamIdx, Var>,
    ) -> HashMap<Var, chc::Term<rty::FunctionParamIdx>> {
        let mut projections = HashMap::new();
        for idx in bty.as_ref().params.indices() {
            let var = match bty.param_kind(idx) {
                BasicBlockTypeParamKind::Local(local, _) => local.into(),
                BasicBlockTypeParamKind::OuterFnParam(outer) => outer_fn_param_vars[&outer],
                BasicBlockTypeParamKind::Synthetic | BasicBlockTypeParamKind::Captured => continue,
            };
            projections.extend(self.env.var_projections(var, chc::Term::var(idx)));
        }
        projections
    }

    fn install_inherited_bb_ty(
        &mut self,
        bb: BasicBlock,
        outer_fn_param_vars: &BTreeMap<rty::FunctionParamIdx, Var>,
    ) {
        let mut bty = self.ctx.basic_block_ty(self.analysis_key, bb).clone();
        let mut projections = self.basic_block_var_projections(&bty, outer_fn_param_vars);
        let mut capture = PrecondCapture::default();
        for (param_idx, param_rty) in bty.as_ref().params.clone().iter_enumerated() {
            if param_rty.ty.to_sort().is_singleton() {
                self.inherit_singleton_function_types(&mut bty, param_idx, outer_fn_param_vars);
                continue;
            }
            let pty = match bty.param_kind(param_idx) {
                BasicBlockTypeParamKind::Local(local, _) => self.env.local_type(local),
                BasicBlockTypeParamKind::OuterFnParam(outer_idx) => {
                    self.env.var_type(outer_fn_param_vars[&outer_idx])
                }
                BasicBlockTypeParamKind::Synthetic => continue,
                BasicBlockTypeParamKind::Captured => unreachable!(),
            };
            let mut ty = param_rty.ty.clone().assert_closed().vacuous();
            ty.inherit_pointer_types(pty.ty.clone(), &mut chc::Term::var);
            ty.inherit_function_types(&pty.ty);
            let clauses = self.env.relate_sub_refined_type(
                &pty.clone().into(),
                &rty::RefinedType::unrefined(ty.clone()),
            );
            self.ctx.extend_clauses(clauses);
            let ty = ty.subst_var(|var| {
                projections
                    .entry(var)
                    .or_insert_with(|| {
                        let value = self.env.var_type(var);
                        let idx = bty.push_captured_param(value.ty.clone().strip_refinement());
                        capture.push(rty::RefinedTypeVar::Free(idx), value);
                        chc::Term::var(idx)
                    })
                    .clone()
            });
            bty.set_param_type(param_idx, ty);
            capture.push(rty::RefinedTypeVar::Free(param_idx), pty);
        }
        capture.push_env_state(&self.env);
        let (precondition, mut names) = capture.finish(&self.env);
        // Of what the block before held, the report names the program's variables.
        names.retain(|_, name| {
            let path = name.downcast_ref::<crate::refine::VarPath>();
            path.is_none_or(|path| self.names_local(path.local))
        });
        bty.set_precondition(precondition);
        bty.describe_precondition(names);
        self.ctx
            .register_basic_block_ty_with_precondition(self.analysis_key, bb, bty);
    }

    /// Gives parameter `param_idx` of a block that inherits this block's state, a value of a
    /// singleton sort, the function types the environment holds it at. Such a value is not
    /// related to the environment, and the function pointers it holds would otherwise keep the
    /// block's unrefined type, under which a call assumes the precondition `true`.
    fn inherit_singleton_function_types(
        &self,
        bty: &mut BasicBlockType,
        param_idx: rty::FunctionParamIdx,
        outer_fn_param_vars: &BTreeMap<rty::FunctionParamIdx, Var>,
    ) {
        let pty = match bty.param_kind(param_idx) {
            BasicBlockTypeParamKind::Local(local, _) if self.env.contains_local(local) => {
                self.env.local_type(local)
            }
            BasicBlockTypeParamKind::OuterFnParam(outer_idx) => {
                self.env.var_type(outer_fn_param_vars[&outer_idx])
            }
            _ => return,
        };
        let mut ty = bty.as_ref().params[param_idx].ty.clone();
        ty.inherit_function_types(&pty.ty);
        bty.set_param_type(param_idx, ty);
    }

    /// Whether the program names `local`, as its debug info says.
    fn names_local(&self, local: Local) -> bool {
        self.debug_name(local).is_some()
    }

    /// The name the program gives `local`, as its debug info says.
    fn debug_name(&self, local: Local) -> Option<rustc_span::Symbol> {
        self.body
            .var_debug_info
            .iter()
            .find_map(|info| match info.value {
                mir::VarDebugInfoContents::Place(place)
                    if place.local == local && place.projection.is_empty() =>
                {
                    Some(info.name)
                }
                _ => None,
            })
    }

    /// Whether the current block writes `local`, mutably borrows it or moves it out.
    fn block_writes(&self, local: Local) -> bool {
        let data = &self.body.basic_blocks[self.basic_block];
        let mut find = FindUse {
            local,
            found: false,
            uses: |context: PlaceContext| context.is_mutating_use() || is_move(context),
        };
        find.visit_basic_block_data(self.basic_block, data);
        find.found
    }

    /// Whether the name of `local` stands for another variable at the end of the current block,
    /// the innermost of that name in scope there (a shadowing `let`).
    fn shadowed_in_block(&self, local: Local) -> bool {
        let Some(name) = self.debug_name(local) else {
            return false;
        };
        let scope = self.body.basic_blocks[self.basic_block]
            .terminator()
            .source_info
            .scope;
        let depth = |mut s: mir::SourceScope, of: mir::SourceScope| {
            let mut depth = 0;
            loop {
                if s == of {
                    return Some(depth);
                }
                s = self.body.source_scopes[s].parent_scope?;
                depth += 1;
            }
        };
        let innermost = self
            .body
            .var_debug_info
            .iter()
            .filter(|info| info.name == name)
            .filter_map(|info| Some((depth(scope, info.source_info.scope)?, info)))
            .min_by_key(|(depth, _)| *depth);
        innermost.is_some_and(|(_, info)| {
            !matches!(info.value, mir::VarDebugInfoContents::Place(place)
                if place.local == local && place.projection.is_empty())
        })
    }

    fn with_assumptions<F, T>(&mut self, assumptions: Vec<impl Into<Assumption>>, callback: F) -> T
    where
        F: FnOnce(&mut Self) -> T,
    {
        let old_env = self.env.clone();
        self.env.extend_assumptions(assumptions);
        let result = callback(self);
        self.env = old_env;
        result
    }

    fn with_assumption<F, T>(&mut self, assumption: impl Into<Assumption>, callback: F) -> T
    where
        F: FnOnce(&mut Self) -> T,
    {
        let old_env = self.env.clone();
        self.env.assume(assumption);
        let result = callback(self);
        self.env = old_env;
        result
    }

    fn type_switch_int<F>(
        &mut self,
        discr: Operand<'tcx>,
        targets: mir::SwitchTargets,
        outer_fn_param_vars: &BTreeMap<rty::FunctionParamIdx, Var>,
        mut callback: F,
    ) where
        F: FnMut(&mut Self, BasicBlock),
    {
        let discr_mir_ty = discr.ty(&self.local_decls, self.tcx);
        let discr_ty = self.operand_type(discr);
        let mut negations = Vec::new();
        for (bits, bb) in targets.iter() {
            let target_term = match (bits, &discr_ty.ty) {
                (0, rty::Type::Bool) => chc::Term::bool(false),
                (1, rty::Type::Bool) => chc::Term::bool(true),
                (_, rty::Type::Int(_) | rty::Type::UInt(_) | rty::Type::Char) => {
                    let size = discr_mir_ty.primitive_size(self.tcx);
                    if discr_mir_ty.is_signed() {
                        chc::Term::int(size.sign_extend(bits))
                    } else {
                        chc::Term::int(bits)
                    }
                }
                _ => unimplemented!(),
            };

            let pos_assumption = {
                let mut builder = PlaceTypeBuilder::default();
                let (_, discr_term) = builder.subsume(discr_ty.clone());
                builder.push_formula(discr_term.equal_to(target_term.clone()));
                builder.build_assumption()
            };
            self.with_assumption(pos_assumption, |ecx| {
                callback(ecx, bb);
                ecx.type_goto(bb, outer_fn_param_vars);
            });
            let neg_assumption = {
                let mut builder = PlaceTypeBuilder::default();
                let (_, discr_term) = builder.subsume(discr_ty.clone());
                builder.push_formula(discr_term.not_equal_to(target_term.clone()));
                builder.build_assumption()
            };
            negations.push(neg_assumption);
        }
        self.with_assumptions(negations, |ecx| {
            callback(ecx, targets.otherwise());
            ecx.type_goto(targets.otherwise(), outer_fn_param_vars);
        });
    }

    fn resolve_callable(
        &self,
        def_id: DefId,
        args: mir_ty::GenericArgsRef<'tcx>,
    ) -> ResolvedCallable<'tcx> {
        if self.ctx.is_fn_trait_method(def_id) {
            // When calling a closure via `Fn`/`FnMut`/`FnOnce` trait,
            // we simply replace the def_id with the closure's function def_id.
            // This skips shims, and makes self arguments mismatch. visitor::RustCallVisitor
            // adjusts the arguments accordingly.
            // `&F: Fn*` for `F: Fn` calls `F` (`impl Fn for &F`), so a call through shared
            // references calls what they point to; `RustCallVisitor` passes the callee the
            // `&F` it takes.
            let callee_ty = peel_shared_refs(args.type_at(0));
            match callee_ty.kind() {
                mir_ty::TyKind::Closure(closure_def_id, closure_args) => {
                    tracing::debug!(?closure_def_id, "closure instance");
                    // closure_args contains [parent_generics..., upvars, return_ty, fn_sig_binder, ...].
                    // Only the parent generics are meaningful to def_ty_with_args; the rest are internal
                    // closure encoding that type_builder.build() cannot handle.
                    let parent_count = self.tcx.generics_of(*closure_def_id).parent_count;
                    let parent_args = self.tcx.mk_args(&closure_args[..parent_count]);
                    ResolvedCallable::Concrete(*closure_def_id, parent_args)
                }
                // A call through `dyn Fn*`, which `check_dyn_instance` rejects.
                mir_ty::TyKind::Dynamic(..) => ResolvedCallable::Concrete(def_id, args),
                mir_ty::TyKind::Param(ty) => ResolvedCallable::Generic(*ty),
                // A function item is a closure without captures: the call runs the function
                // under its own contract. `RustCallVisitor` passes it the call's arguments
                // untupled.
                mir_ty::TyKind::FnDef(fn_def_id, fn_args) => {
                    let typing_env = self.typing_env;
                    match mir_ty::Instance::try_resolve(self.tcx, typing_env, *fn_def_id, fn_args) {
                        Ok(Some(instance)) => {
                            ResolvedCallable::Concrete(instance.def_id(), instance.args)
                        }
                        _ => self.tcx.dcx().span_fatal(
                            self.call_span(def_id),
                            format!(
                                "thrust: a call of the function item `{callee_ty}` through an \
                                 `Fn` bound is not supported: it names a trait method whose \
                                 impl depends on the caller's type parameters"
                            ),
                        ),
                    }
                }
                kind => self.tcx.dcx().span_fatal(
                    self.call_span(def_id),
                    format!(
                        "thrust: a call through an `Fn` bound at `{}` is not supported: only a \
                         closure, a function item or a shared reference to one can be called \
                         ({kind:?})",
                        args.type_at(0)
                    ),
                ),
            }
        } else {
            let typing_env = self.typing_env;
            let instance =
                mir_ty::Instance::try_resolve(self.tcx, typing_env, def_id, args).unwrap();
            match instance {
                Some(instance) => ResolvedCallable::Concrete(instance.def_id(), instance.args),
                None => ResolvedCallable::Unresolved,
            }
        }
    }

    /// Whether the call needs `Ghost`'s `Deref` impl, directly (`*g`) or through a generic
    /// callee's bound.
    ///
    /// The impl exists so that a formula can use a `Ghost` field as its content. A `Ghost`
    /// value has no content at run time, so executable code must not observe it through it.
    fn needs_ghost_formula_impl(&self, def_id: DefId, args: mir_ty::GenericArgsRef<'tcx>) -> bool {
        let deref_trait = self.tcx.lang_items().deref_trait();
        let ghost_model = self.ctx.def_ids().ghost_model();
        self.tcx
            .predicates_of(def_id)
            .instantiate(self.tcx, args)
            .predicates
            .iter()
            .filter_map(|clause| clause.as_trait_clause())
            .any(|pred| {
                let pred = pred.skip_binder();
                Some(pred.def_id()) == deref_trait
                    && pred.self_ty().ty_adt_def().map(|adt| adt.did()) == ghost_model
            })
    }

    /// Whether the call is a `PartialEq` method at a type that holds a `Ghost` (`Option<S>` of a
    /// struct `S` with a `Ghost` field and a hand-written `eq`). Such a call has no contract: the
    /// specs of `PartialEq` are bounded by `ModelEq`, which fails on a `Ghost`.
    fn compares_ghost(&self, def_id: DefId, args: mir_ty::GenericArgsRef<'tcx>) -> bool {
        self.tcx.trait_of_assoc(def_id) == self.tcx.lang_items().eq_trait()
            && args
                .types()
                .any(|ty| analyze::model_eq::compares_ghost(self.tcx, ty))
    }

    /// Keeps the function a call of `def_id` reaches, for the report: the one the call resolves to,
    /// or the trait method itself when the callee depends on the caller's type parameters.
    fn record_called_fn(&self, def_id: DefId, args: mir_ty::GenericArgsRef<'tcx>) {
        let callee = match self.resolve_callable(def_id, args) {
            ResolvedCallable::Concrete(resolved_def_id, _) => resolved_def_id,
            ResolvedCallable::Generic(_) | ResolvedCallable::Unresolved => def_id,
        };
        self.ctx.called_fns().record(self.local_def_id, callee);
    }

    fn callable_ty(
        &mut self,
        def_id: DefId,
        args: mir_ty::GenericArgsRef<'tcx>,
    ) -> rty::Type<rty::Closed> {
        let caller_def_id = self.type_builder.owner_fn_id();
        let resolved = self.resolve_callable(def_id, args);
        self.check_dyn_instance(def_id, args, &resolved);
        if self.needs_ghost_formula_impl(def_id, args) {
            self.tcx.dcx().fatal(format!(
                "a Ghost value cannot be used in executable code: `{}` in `{}` needs the \
                 `Deref` impl of `Ghost`, which only specifications may use",
                self.tcx.def_path_str_with_args(def_id, args),
                self.tcx.def_path_str(caller_def_id),
            ));
        }
        match resolved {
            ResolvedCallable::Generic(param_ty) => self
                .type_builder
                .closure_param_contract(param_ty)
                .expect("unknown closure type")
                .into(),
            ResolvedCallable::Unresolved => {
                // The type inferred from a default body is not the type of the impls that
                // override it, so a call that may reach any of them takes the unspecified type.
                if !self.ctx.trait_method_contract_written(def_id) {
                    return self.abstract_callable_ty(def_id, args);
                }
                match self.ctx.def_ty_with_args(def_id, args, caller_def_id) {
                    Some(def_ty) => {
                        self.ctx.record_dispatched_call(
                            self.type_builder.owner_fn_id(),
                            def_id,
                            args,
                        );
                        self.ctx.record_dispatched_fn_mut_impls(def_id);
                        // The spec leaves to the impls what the method does, so the call gives
                        // the relation that `post!` names. An impl's contract says it of the
                        // arguments it accepts, which are to be all of them.
                        if self.ctx.trait_specs_leave_contract_to_impls(def_id) {
                            return self.abstract_callable_ty(def_id, args);
                        }
                        def_ty.ty
                    }
                    None => {
                        if self.ctx.trait_contract_promised(def_id) {
                            self.ctx
                                .bug_missed_trait_contract(self.call_span(def_id), def_id);
                        }
                        tracing::debug!(?def_id, ?args, "using abstract trait method type");
                        self.abstract_callable_ty(def_id, args)
                    }
                }
            }
            ResolvedCallable::Concrete(resolved_def_id, resolved_args) => {
                if !resolved_def_id.is_local() {
                    let bounds = analyze::trait_bounds(self.tcx, resolved_def_id, resolved_args);
                    self.ctx
                        .check_bound_impls(caller_def_id, self.typing_env, bounds);
                }
                // The impl the call resolves to is the one that runs, so its spec is used when it
                // has one: an extern spec of a std impl, or a local impl method's own contract,
                // where the trait writes none. A trait-level spec may hold only by assuming a bound
                // of its own (`I: IntoIteratorSpec` of `IntoIterator::into_iter`), which the
                // resolved impl does not need (the blanket `impl<I: Iterator> IntoIterator for I`).
                // A local impl method without a contract of its own takes the trait's, when the
                // trait writes one; a contract the trait leaves to inference from its default body
                // is not the impl's, which is inferred from the impl's own body.
                if resolved_def_id != def_id
                    && !self.ctx.takes_trait_contract(def_id, resolved_def_id)
                {
                    if let Some(def_ty) =
                        self.ctx
                            .def_ty_with_args(resolved_def_id, resolved_args, caller_def_id)
                    {
                        return def_ty.ty;
                    }
                }
                // A trait-level spec of `std.rs` describes std's impls and the crate's own, whose
                // bodies are checked against it; an impl from another crate is checked by
                // nothing, so it takes no trait-level spec.
                let unchecked_foreign_impl =
                    analyze::is_unchecked_foreign_impl(self.tcx, def_id, resolved_def_id);
                if unchecked_foreign_impl {
                    return self.unspecified_extern_ty(def_id, resolved_def_id, resolved_args);
                }
                let def_ty = if resolved_def_id == def_id {
                    self.ctx
                        .running_def_ty_with_args(def_id, args, caller_def_id)
                } else {
                    self.ctx.def_ty_with_args(def_id, args, caller_def_id)
                };
                if let Some(def_ty) = def_ty {
                    // otherwise nothing asks for a deferred impl method's type and its body goes unchecked
                    if resolved_def_id != def_id {
                        let resolved_ty = self.ctx.def_ty_with_args(
                            resolved_def_id,
                            resolved_args,
                            caller_def_id,
                        );
                        // The body is checked against the trait's contract at the arguments the
                        // impl gives the trait. Where that is not the contract handed out here, the
                        // body is checked against this one too.
                        let is_checked_here = resolved_ty.is_some()
                            && !self.ctx.typed_by_another_contract(
                                (def_id, args),
                                (resolved_def_id, resolved_args),
                                caller_def_id,
                            );
                        if resolved_def_id.is_local() && !is_checked_here {
                            self.ctx.record_dispatched_call(caller_def_id, def_id, args);
                        }
                    }
                    return def_ty.ty;
                }
                if resolved_def_id == def_id && !def_id.is_local() {
                    return self.unspecified_extern_ty(def_id, def_id, args);
                }
                if resolved_def_id == def_id {
                    self.fatal_uncovered_instance(def_id, args, caller_def_id);
                }
                tracing::info!(?def_id, ?resolved_def_id, ?resolved_args, "resolved");
                let Some(def_ty) =
                    self.ctx
                        .def_ty_with_args(resolved_def_id, resolved_args, caller_def_id)
                else {
                    if self.compares_ghost(def_id, args) {
                        self.tcx.dcx().fatal(format!(
                            "a Ghost value cannot be compared in executable code: `{}` in `{}` \
                             compares values holding a `Ghost`, which their `PartialEq` leaves \
                             out, so it is not equality of their models",
                            self.tcx.def_path_str_with_args(def_id, args),
                            self.tcx.def_path_str(caller_def_id),
                        ));
                    }
                    // Also reached when the def's only specification is an extern spec written
                    // for another instantiation of it (see `bind_spec_args`).
                    if !resolved_def_id.is_local() {
                        return self.unspecified_extern_ty(def_id, resolved_def_id, resolved_args);
                    }
                    self.fatal_uncovered_instance(resolved_def_id, resolved_args, caller_def_id);
                };
                def_ty.ty
            }
        }
    }

    /// Stops at a call of a local function at arguments no definition of it covers: its only
    /// definition is an extern spec that fixes a type or const argument or bounds an associated
    /// type, and the call is at other arguments, or at a type or const parameter of the caller,
    /// where the spec's instances cannot be told apart from the others. Or `def_id` is a closure of
    /// a function that is not analyzed, which that function passes to analyzed code.
    fn fatal_uncovered_instance(
        &self,
        def_id: DefId,
        args: mir_ty::GenericArgsRef<'tcx>,
        caller_def_id: DefId,
    ) -> ! {
        if self.tcx.is_closure_like(def_id) {
            self.tcx.dcx().span_fatal(
                self.tcx.def_span(def_id),
                format!(
                    "`{}`, a closure of a body Thrust does not analyze, is called in `{}`, and has \
                     no contract to check the call against: use a function in its place",
                    self.tcx.def_path_str(def_id),
                    self.tcx.def_path_str(caller_def_id),
                ),
            );
        }
        self.tcx.dcx().fatal(format!(
            "`{}`, called in `{}`, has no specification at these arguments: its extern spec \
             covers only the instances its tail call names (a fixed or repeated argument, as in \
             `f::<T, T>`, which covers the calls whose two arguments are equal, or a bounded \
             associated type), and this call is not one of them",
            self.tcx.def_path_str_with_args(def_id, args),
            self.tcx.def_path_str(caller_def_id),
        ))
    }

    /// The type of `def_id`, a function of another crate that has no specification at `args`, which
    /// the code names as `called` (a trait method resolved to `def_id`, or `def_id` itself): its
    /// precondition is `false`, so a call must be unreachable, as Creusot specifies a contractless
    /// external function. This is how a panic reaches its entry points (`panic_fmt`,
    /// `assert_failed`, ...) and the constructors of its payload (`fmt::Arguments::new_v1`, ...),
    /// which only a panicking path calls. A call that may be on a path that does not panic, and a
    /// function pointer made of the function, whose calls are under the same rule, stop the
    /// analysis.
    fn unspecified_extern_ty(
        &self,
        called: DefId,
        def_id: DefId,
        args: mir_ty::GenericArgsRef<'tcx>,
    ) -> rty::Type<rty::Closed> {
        let name = self.tcx.def_path_str_with_args(def_id, args);
        let owner = self.tcx.def_path_str(self.type_builder.owner_fn_id());
        let subject = if !self.calls_here(called) {
            Some(format!(
                "thrust: no specification of `{name}`, of which `{owner}` makes a function pointer"
            ))
        } else if !self.diverges(def_id) && !self.only_diverges_after() {
            Some(format!(
                "thrust: no specification of `{name}`, which `{owner}` calls"
            ))
        } else {
            None
        };
        if let Some(subject) = subject {
            let help = "to call it, give the call a contract: call it through a function marked \
                        `#[thrust::trusted]` with `requires` and `ensures`, or write a \
                        specification of it as Thrust's `std.rs` does (`#[thrust::extern_spec_fn]`)";
            self.tcx
                .dcx()
                .struct_span_fatal(self.call_span(called), subject)
                .with_help(help)
                .emit();
        }
        self.type_builder
            .build_unreachable_function_type(def_id, args)
            .into()
    }

    /// Whether every path from the current block ends in a call that does not return or in
    /// `Unreachable`, as the blocks that build a panic's payload do; a path that comes back to a
    /// block already seen ends nowhere else. Whether [`Self::unspecified_extern_ty`] stops depends on
    /// it.
    fn only_diverges_after(&self) -> bool {
        let mut visited = std::collections::HashSet::new();
        let mut pending = vec![self.basic_block];
        while let Some(bb) = pending.pop() {
            if !visited.insert(bb) {
                continue;
            }
            match &self.body.basic_blocks[bb].terminator().kind {
                TerminatorKind::Call { target: None, .. } | TerminatorKind::Unreachable => {}
                TerminatorKind::Call {
                    target: Some(target),
                    ..
                }
                | TerminatorKind::Goto { target }
                | TerminatorKind::Assert { target, .. }
                | TerminatorKind::Drop { target, .. } => pending.push(*target),
                TerminatorKind::SwitchInt { targets, .. } => pending.extend(targets.all_targets()),
                _ => return false,
            }
        }
        true
    }

    /// Whether the current block's terminator calls `def_id` by name (a trait method by the trait's
    /// method); a function pointer made of it in a statement is not a call.
    fn calls_here(&self, def_id: DefId) -> bool {
        let TerminatorKind::Call { func, .. } =
            &self.body.basic_blocks[self.basic_block].terminator().kind
        else {
            return false;
        };
        func.const_fn_def()
            .is_some_and(|(callee, _)| callee == def_id)
    }

    /// Whether `def_id` returns `!`, as the panic entry points do.
    fn diverges(&self, def_id: DefId) -> bool {
        self.tcx
            .fn_sig(def_id)
            .skip_binder()
            .output()
            .skip_binder()
            .is_never()
    }

    /// The span of the code of the current block that calls or names `def_id`: its terminator,
    /// or a statement naming the function.
    fn call_span(&self, def_id: DefId) -> rustc_span::Span {
        let data = &self.body.basic_blocks[self.basic_block];
        let names = |operand: &Operand<'tcx>| {
            operand
                .const_fn_def()
                .is_some_and(|(callee, _)| callee == def_id)
        };
        let statement = data.statements.iter().find(|stmt| match &stmt.kind {
            StatementKind::Assign(assign) => match &assign.1 {
                Rvalue::Cast(_, operand, _) | Rvalue::Use(operand) => names(operand),
                _ => false,
            },
            _ => false,
        });
        let terminator = data.terminator();
        let calls = matches!(&terminator.kind, TerminatorKind::Call { func, .. } if names(func));
        match statement {
            Some(stmt) if !calls => stmt.source_info.span,
            _ => terminator.source_info.span,
        }
    }

    fn abstract_callable_ty(
        &self,
        def_id: DefId,
        args: mir_ty::GenericArgsRef<'tcx>,
    ) -> rty::Type<rty::Closed> {
        self.ctx
            .unspecified_trait_method_ty_assumed_total(&self.type_builder, def_id, args)
            .into()
    }

    /// Keeps the callee's type for the candidate atoms of the loop this block is in.
    fn record_called_fn_ty(&mut self, ty: &rty::Type<rty::Closed>) {
        let Some(fn_ty) = ty.as_function() else {
            return;
        };
        self.ctx
            .record_called_fn_ty(self.analysis_key, self.basic_block, fn_ty.clone());
    }

    fn type_call<I>(
        &mut self,
        func: Operand<'tcx>,
        args: I,
        destination: Local,
        mut expected_ret: rty::RefinedType<Var>,
    ) -> rty::RefinedType<Var>
    where
        I: IntoIterator<Item = Operand<'tcx>>,
    {
        let mut args = args.into_iter();
        match self.builtin_call(&func) {
            Some(BuiltinCall::BoxNew) => {
                self.type_box(args.next().expect("Box::new argument"), &expected_ret);
                return expected_ret;
            }
            Some(BuiltinCall::Forget) => {
                let value = args.next().expect("mem::forget argument");
                self.require_lock_invariants_of_operand(value);
                self.type_forget(&expected_ret);
                return expected_ret;
            }
            Some(BuiltinCall::ManuallyDropNew) => {
                let value = args.next().expect("ManuallyDrop::new argument");
                self.type_manually_drop_new(value, &expected_ret);
                return expected_ret;
            }
            Some(BuiltinCall::ProofBranch) => {
                self.type_proof_branch(&expected_ret);
                return expected_ret;
            }
            None => {}
        }

        let (mut func_ty, expected_args) = self.callee_type(func, args);
        // The contract may ask of its variables what the result has as a value of a run.
        let ret_sort = func_ty.ret.ty.to_sort();
        if let Some(in_ranges) = self.env.result_in_type_ranges(destination, &ret_sort) {
            let in_ranges = rty::Refinement::<rty::Closed>::from(in_ranges);
            let in_ranges = in_ranges.map_free_var(|v| match v {});
            func_ty.ret.refinement.push_conj(in_ranges);
        }
        let mut arguments = HashMap::new();
        expected_ret
            .ty
            .inherit_pointer_types(func_ty.ret.ty.clone(), &mut |idx| {
                let var = arguments
                    .entry(idx)
                    .or_insert_with(|| self.env.immut_bind_tmp(expected_args[idx].clone()));
                chc::Term::var(*var)
            });
        let clauses = self.relate_fn_sub_type(func_ty, expected_args, expected_ret.clone());
        self.ctx.extend_clauses(clauses);
        expected_ret
    }

    /// The result of a call under `THRUST_CALL_RESULT_DIRECT=1`: the callee's return type with
    /// each parameter it names bound to a temporary holding the argument, after the check of the
    /// precondition.
    fn type_call_direct<I>(&mut self, func: Operand<'tcx>, args: I) -> rty::RefinedType<Var>
    where
        I: IntoIterator<Item = Operand<'tcx>>,
    {
        let (func_ty, expected_args) = self.callee_type(func, args);
        let expected_args = call_args(expected_args, func_ty.abi);
        let ret = subst_singleton_params(*func_ty.ret, &singleton_params(&func_ty.params));
        let argument = Checks::Argument.record();
        let clauses = relate_param_sub_types(
            func_ty.params,
            &expected_args,
            &mut self.env.build_clause(),
            Some(&self.ctx.enum_defs),
        );
        drop(argument);
        self.ctx.extend_clauses(clauses);
        let mut arguments = HashMap::new();
        let ret = ret.subst_var(|idx| {
            let var = arguments
                .entry(idx)
                .or_insert_with(|| self.env.immut_bind_tmp(expected_args[idx].clone()));
            chc::Term::var(*var)
        });
        // The facts of the result's type, as the template has them from the subtyping: a block
        // that inherits this one's state takes the refinements of its bindings without them. For a
        // singleton sort, the refinement may still say what the call does to `&mut` arguments.
        self.with_type_facts(ret)
    }

    fn builtin_call(&self, func: &Operand<'tcx>) -> Option<BuiltinCall> {
        let (def_id, _) = func.const_fn_def()?;
        if Some(def_id) == self.ctx.def_ids().box_new() {
            Some(BuiltinCall::BoxNew)
        } else if self
            .tcx
            .is_diagnostic_item(rustc_span::sym::mem_forget, def_id)
        {
            Some(BuiltinCall::Forget)
        } else if self.is_manually_drop_new(def_id) {
            Some(BuiltinCall::ManuallyDropNew)
        } else if Some(def_id) == self.ctx.def_ids().proof_branch() {
            Some(BuiltinCall::ProofBranch)
        } else {
            None
        }
    }

    /// The type of the callee of a call that is not a [`BuiltinCall`], and the types of its
    /// arguments.
    fn callee_type<I>(
        &mut self,
        func: Operand<'tcx>,
        args: I,
    ) -> (
        rty::FunctionType,
        IndexVec<rty::FunctionParamIdx, rty::RefinedType<Var>>,
    )
    where
        I: IntoIterator<Item = Operand<'tcx>>,
    {
        // TODO: handle const_fn_def on Env side
        if let Some((_, generic_args)) = func.const_fn_def() {
            // Before any translation of such a function item's type, which has one more
            // parameter than its use expects.
            self.reject_ghost_fn_items_in(generic_args);
        }
        let func_ty = if let Some((def_id, args)) = func.const_fn_def() {
            self.record_called_fn(def_id, args);
            let ty = self.callable_ty(def_id, args);
            if self.ctx.pass_options.wants_loop_heads() {
                self.record_called_fn_ty(&ty);
            }
            ty.vacuous()
        } else {
            self.operand_type(func.clone()).ty
        };
        let operands: Vec<_> = args.into_iter().collect();
        let mut expected_args: IndexVec<_, _> = operands
            .iter()
            .map(|op| self.operand_refined_type(op.clone()))
            .collect();
        if let Some((def_id, generic_args)) = func.const_fn_def() {
            self.cover_unanalyzed_call(def_id, generic_args, &operands, &expected_args);
            self.release_called_closure(def_id, generic_args, &operands);
            self.push_ghost_const_args(def_id, generic_args, &mut expected_args);
        }
        let rty::Type::Function(mut func_ty) = func_ty else {
            panic!("unexpected def type: {:?}", func_ty);
        };
        if self.in_proof {
            // The length of a slice is in the range of `usize` because a run's slices fit in
            // memory (see [`Self::in_proof`]): here the range is a goal, where the result enters
            // the type.
            func_ty.ret.ty = func_ty.ret.ty.without_width();
        }
        if let Some((def_id, generic_args)) = func.const_fn_def() {
            let callee = self.called_fn_item(def_id, generic_args);
            if !self.tcx.is_closure_like(callee.0) && func_ty.abi == rty::FunctionAbi::Rust {
                let span = func.span(&*self.body);
                self.require_params_in_ranges(callee, &mut func_ty, &mut expected_args, span);
            }
        }
        (func_ty, expected_args)
    }

    /// The function whose parameters a call of `def_id` at `args` passes its arguments to: a function
    /// item that is called through an `Fn` bound, which `RustCallVisitor` passes them one by one.
    fn called_fn_item(
        &self,
        def_id: DefId,
        args: mir_ty::GenericArgsRef<'tcx>,
    ) -> (DefId, mir_ty::GenericArgsRef<'tcx>) {
        if self.ctx.is_fn_trait_method(def_id) {
            if let mir_ty::TyKind::FnDef(item, item_args) = peel_shared_refs(args.type_at(0)).kind()
            {
                return (*item, item_args);
            }
        }
        (def_id, args)
    }

    /// Whether an argument, bound at `binding`, may go without some of the facts of `facts_ty`, those
    /// that `types` gives for the type `written` of its parameter where the type parameters stand for
    /// `args` ([`analyze::Analyzer::facts_ty`]): what stands for them says more than a value of a run
    /// is known to have ([`ArrayLengthTypes::of_run_values`]), or the argument is a ghost, whose
    /// type's facts are asked where it is made and nowhere else.
    fn may_lack_facts(
        &self,
        (types, facts_ty): (&ArrayLengthTypes<'tcx>, &rty::Type<rty::Closed>),
        written: mir_ty::Ty<'tcx>,
        args: mir_ty::GenericArgsRef<'tcx>,
        binding: &rty::Type<rty::Closed>,
    ) -> bool {
        use mir_ty::TypeVisitableExt as _;
        if !written.has_non_region_param() {
            return false;
        }
        let run_types = self.ctx.run_value_types(&self.type_builder);
        let run_ty = run_types
            .build(mir_ty::EarlyBinder::bind(written).instantiate(self.tcx, args))
            .map(rty::Type::strip_refinement)
            .filter(|ty| ty.to_sort() == binding.to_sort());
        *facts_ty != run_ty.unwrap_or_else(|| binding.clone())
            || !types.enum_payloads().includes(&run_types.enum_payloads())
    }

    /// Requires of an argument that may go without some facts ([`Self::may_lack_facts`]) that the parts
    /// of it which stand for type parameters are in the ranges of their types
    /// ([`rty::argument_in_ranges`]): what is shown of a function over its type parameters, or
    /// trusted, is of values in them.
    fn require_params_in_ranges(
        &mut self,
        (def_id, generic_args): (DefId, mir_ty::GenericArgsRef<'tcx>),
        func_ty: &mut rty::FunctionType,
        args: &mut IndexVec<rty::FunctionParamIdx, rty::RefinedType<Var>>,
        span: rustc_span::Span,
    ) {
        use mir_ty::TypeVisitableExt as _;
        let sig = self.tcx.fn_sig(def_id).instantiate_identity();
        let sig = self.tcx.instantiate_bound_regions_with_erased(sig);
        for (idx, written) in sig.inputs().iter().enumerate() {
            if !written.has_non_region_param() {
                continue;
            }
            let idx = rty::FunctionParamIdx::from(idx);
            let param_ty = func_ty.params[idx].ty.clone().strip_refinement();
            let types = self.ctx.array_length_types(&self.type_builder);
            let facts_ty = self
                .ctx
                .facts_ty(&types, *written, generic_args, &param_ty)
                .unwrap_or_else(|| {
                    let error = analyze::array_lengths_error(*written);
                    self.tcx.dcx().span_fatal(span, error)
                });
            if !self.may_lack_facts((&types, &facts_ty), *written, generic_args, &param_ty) {
                continue;
            }
            let payloads = types.enum_payloads();
            let enums = rty::EnumsAtInstance::new(&self.ctx.enum_defs, &payloads);
            let generic = self.ctx.uninstantiated_ty(def_id, *written);
            let value = chc::Term::var(rty::RefinedTypeVar::Value);
            let borrows = !analyze::local_def::borrow_may_escape(self.tcx, def_id, idx.index());
            let (in_ranges, ranges) = match (&facts_ty, &generic) {
                // What the callee leaves there is its own, made of values in the ranges.
                (rty::Type::Pointer(ty), rty::Type::Pointer(generic)) if borrows => {
                    let (ty, generic) = (&ty.elem.ty, &generic.elem.ty);
                    rty::argument_in_ranges(ty, generic, value.mut_current(), &enums)
                }
                _ => rty::argument_in_ranges(&facts_ty, &generic, value, &enums),
            };
            self.ctx.register_type_ranges(ranges, &enums);
            let (lengths, _) = self.push_unknown_lengths(&types, &mut func_ty.params, args);
            let mut checks = with_lengths(in_ranges.into(), &lengths);
            let mut checked = idx;
            if !lengths.is_empty() {
                // A parameter's refinement names itself as its value, and otherwise only the
                // parameters before it.
                checked = func_ty.params.last_index().expect("the lengths were added");
                checks = checks.map_var(|v| match v {
                    rty::RefinedTypeVar::Value => rty::RefinedTypeVar::Free(idx),
                    rty::RefinedTypeVar::Free(length) if length == checked => {
                        rty::RefinedTypeVar::Value
                    }
                    v => v,
                });
            }
            func_ty.params[checked].refinement.push_conj(checks);
        }
    }

    /// A variable of the value of each length in `types` that is a const parameter
    /// ([`Self::array_length_var`]).
    fn bind_unknown_lengths(
        &mut self,
        types: &ArrayLengthTypes<'tcx>,
    ) -> Vec<(chc::UserQuantifiedVarId, Var)> {
        let lengths = types.unknown_lengths().into_iter();
        lengths
            .map(|(ct, length)| (length, self.array_length_var(ct)))
            .collect()
    }

    /// Adds to `params`, and to `args` for them, the lengths in `types` that are const parameters
    /// ([`Self::bind_unknown_lengths`]), and returns their terms over each.
    fn push_unknown_lengths(
        &mut self,
        types: &ArrayLengthTypes<'tcx>,
        params: &mut IndexVec<rty::FunctionParamIdx, rty::RefinedType<rty::FunctionParamIdx>>,
        args: &mut IndexVec<rty::FunctionParamIdx, rty::RefinedType<Var>>,
    ) -> (LengthTerms<rty::FunctionParamIdx>, LengthTerms<Var>) {
        let lengths = self.bind_unknown_lengths(types);
        if args.is_empty() && !lengths.is_empty() {
            // Without the parameter that only makes `params` nonempty.
            params.raw.clear();
        }
        let uint = self.type_builder.build(self.tcx.types.usize).ty;
        let (mut of_params, mut of_args) = (LengthTerms::new(), LengthTerms::new());
        for (length, var) in lengths {
            let value = chc::Term::var(rty::RefinedTypeVar::Free(var));
            let equals = chc::Term::var(rty::RefinedTypeVar::Value).equal_to(value.clone());
            args.push(rty::RefinedType::new(
                uint.clone().vacuous(),
                chc::Formula::Atom(equals).into(),
            ));
            let param = params.push(rty::RefinedType::unrefined(uint.clone().vacuous()));
            of_params.insert(length, chc::Term::var(rty::RefinedTypeVar::Free(param)));
            of_args.insert(length, value);
        }
        (of_params, of_args)
    }

    /// Checks the function pointers among the captures `captures` of a closure value built here
    /// against the types its body is analyzed with, as a direct call of the closure checks its
    /// receiver. A `pre!` or `post!` of the closure states the body's contract as a formula of the
    /// closure value, which says nothing of a function pointer the closure holds: such a value has
    /// no term, so without this check the body's assumption of what the pointer returns holds of
    /// no closure the program builds. The refinements of the captures are left to the calls: they
    /// are part of the closure's precondition, which a direct call and a `pre!` require, and one
    /// that no built value meets says that the closure is never called.
    /// Outside its body the closure's pointers are then opaque (`Unrefined::closure` in
    /// `refine::template`).
    fn check_closure_captures(
        &mut self,
        def_id: DefId,
        args: mir_ty::GenericArgsRef<'tcx>,
        captures: &PlaceType,
    ) {
        let parent_count = self.tcx.generics_of(def_id).parent_count;
        let parent_args = self.tcx.mk_args(&args[..parent_count]);
        let caller_def_id = self.type_builder.owner_fn_id();
        let Some(def_ty) = self
            .ctx
            .def_ty_with_args(def_id, parent_args, caller_def_id)
        else {
            // A closure without a type is one in a body Thrust skips: no body is analyzed under
            // its capture types, and it has no contract a `pre!`, `post!` or call could read.
            return;
        };
        let expected = def_ty
            .ty
            .as_function()
            .expect("closure def type is a function")
            .closure_captures()
            .strip_refinement();
        let expected = rty::RefinedType::unrefined(expected);
        let clauses = self
            .env
            .relate_sub_refined_type(&captures.clone().into(), &expected);
        self.ctx.extend_clauses(clauses);
    }

    /// Appends to `expected_args` the const arguments of a call of `def_id` at `generic_args` for
    /// the const parameters `def_id` takes as ghost arguments ([`analyze::ghost_const`]): a value,
    /// or the caller's own ghost argument for the parameter the call passes on.
    fn push_ghost_const_args(
        &mut self,
        def_id: DefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        expected_args: &mut IndexVec<rty::FunctionParamIdx, rty::RefinedType<Var>>,
    ) {
        for ghost in analyze::ghost_const::ghost_consts(self.ctx(), def_id) {
            let index = ghost
                .param_index
                .expect("a callee's ghost argument is a parameter");
            let ct = generic_args[index as usize].expect_const();
            let operand = Operand::Constant(Box::new(mir::ConstOperand {
                span: rustc_span::DUMMY_SP,
                user_ty: None,
                const_: mir::Const::Ty(ghost.ty, ct),
            }));
            expected_args.push(self.operand_refined_type(operand));
        }
    }

    fn type_box(&mut self, value: Operand<'tcx>, expected: &rty::RefinedType<Var>) {
        let value = self.operand_type(value);
        let pointer = expected.ty.as_pointer().expect("Box::new return type");
        let clauses = self
            .env
            .relate_sub_refined_type(&value.clone().into(), &pointer.elem);
        self.ctx.extend_clauses(clauses);

        let mut builder = PlaceTypeBuilder::default();
        let (_, term) = builder.subsume(value);
        let boxed = builder.build(expected.ty.clone(), term.boxed());
        let clauses = self.env.relate_sub_refined_type(&boxed.into(), expected);
        self.ctx.extend_clauses(clauses);
    }

    /// `std::mem::forget(x)`: `x` is consumed and nothing is dropped.
    fn type_forget(&mut self, expected: &rty::RefinedType<Var>) {
        let unit: rty::RefinedType<Var> = rty::RefinedType::unrefined(rty::Type::unit());
        let clauses = self.env.relate_sub_refined_type(&unit, expected);
        self.ctx.extend_clauses(clauses);
    }

    fn type_proof_branch(&mut self, expected: &rty::RefinedType<Var>) {
        let clauses = self
            .env
            .relate_sub_refined_type(&proof_branch_value(), expected);
        self.ctx.extend_clauses(clauses);
    }

    fn is_manually_drop_new(&self, def_id: DefId) -> bool {
        let Some(impl_def_id) = self.tcx.inherent_impl_of_assoc(def_id) else {
            return false;
        };
        let self_ty = self.tcx.type_of(impl_def_id).skip_binder();
        self.tcx.item_name(def_id).as_str() == "new"
            && self_ty
                .ty_adt_def()
                .is_some_and(|adt| adt.is_manually_drop())
    }

    /// `ManuallyDrop::new(value)`: the struct of its one field, `value`, which is never dropped.
    fn type_manually_drop_new(&mut self, value: Operand<'tcx>, expected: &rty::RefinedType<Var>) {
        let value = self.operand_type(value);
        let field = expected
            .ty
            .as_tuple()
            .and_then(|tuple| tuple.elems[0].ty.as_pointer())
            .expect("ManuallyDrop is the tuple of its boxed value");
        let clauses = self
            .env
            .relate_sub_refined_type(&value.clone().into(), &field.elem);
        self.ctx.extend_clauses(clauses);

        let mut builder = PlaceTypeBuilder::default();
        let (_, term) = builder.subsume(value);
        let wrapped = builder.build(expected.ty.clone(), chc::Term::tuple(vec![term.boxed()]));
        let clauses = self.env.relate_sub_refined_type(&wrapped.into(), expected);
        self.ctx.extend_clauses(clauses);
    }

    /// The operand a ghost term at the current terminator reads for the variable `name`: the
    /// binding Rust's scoping resolves it to ([`bindings_in_scope`], as the liveness the block
    /// parameters come from resolves it), when it holds a value here. A variable a closure body
    /// reads from its captures is a place of the closure's environment (`*((*_1).0)`), which is
    /// read as such.
    fn operand_of_name(&self, name: rustc_span::symbol::Ident) -> Option<Operand<'tcx>> {
        let scope = self.body.basic_blocks[self.basic_block]
            .terminator()
            .source_info
            .scope;
        self.operand_of_name_in(name, scope)
    }

    /// The value here of the variable `name` stands for in `scope`.
    fn operand_of_name_in(
        &self,
        name: rustc_span::symbol::Ident,
        scope: mir::SourceScope,
    ) -> Option<Operand<'tcx>> {
        let mut found: Option<Operand<'tcx>> = None;
        for vdi in bindings_in_scope(self.tcx, &self.body, name, scope) {
            let operand = match &vdi.value {
                mir::VarDebugInfoContents::Place(place) => {
                    if !self.is_defined(place.local) {
                        continue;
                    }
                    Operand::Copy(
                        self.window_reads.read_by_formula(
                            self.tcx,
                            &self.body,
                            self.body.basic_blocks[self.basic_block]
                                .terminator()
                                .source_info
                                .span,
                            *place,
                        ),
                    )
                }
                mir::VarDebugInfoContents::Const(constant) => {
                    Operand::Constant(Box::new(*constant))
                }
            };
            match &found {
                None => found = Some(operand),
                Some(prev) if *prev == operand => {}
                Some(_) => self.tcx.dcx().fatal(format!(
                    "ghost term refers to `{name}`, which is ambiguous here: one scope binds \
                     several variables of this name. Rename the variables to disambiguate."
                )),
            }
        }

        found
    }

    /// `proof_assert!` and `assume!`: the formula over the live variables it names holds from
    /// here on, checked here for `proof_assert!` and assumed unchecked for `assume!`, as Creusot's
    /// `proof_assert!` and Verus's `assert` and `assume` are. The variables are those a ghost
    /// term reads ([`Self::operand_of_name`]).
    fn type_formula_statement(
        &mut self,
        marker: FormulaMarker,
        formula_fn_def_id: DefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        formula_fn: FormulaFn<'tcx>,
        span: rustc_span::Span,
        outer_fn_param_vars: &BTreeMap<rty::FunctionParamIdx, Var>,
    ) {
        let what = match marker {
            FormulaMarker::Assert => "proof_assert!",
            FormulaMarker::Assume => "assume!",
            FormulaMarker::Ghost | FormulaMarker::Choose => {
                unreachable!("not a statement checked or assumed where it is written")
            }
        };
        let scope = self.body.basic_blocks[self.basic_block]
            .terminator()
            .source_info
            .scope;
        let vars = self.formula_vars(
            what,
            formula_fn_def_id,
            generic_args,
            &formula_fn,
            mir::SourceInfo { span, scope },
            outer_fn_param_vars,
        );
        let formula = formula_fn.formula().clone().map_var(|idx| vars[idx]);
        if marker == FormulaMarker::Assert {
            let _checks = Checks::ProofAssert.record();
            self.check_formula(
                formula_fn
                    .witnessed_formula()
                    .clone()
                    .map_var(|idx| vars[idx]),
            );
        } else {
            self.ctx.record_assumption(analyze::AssumeSite {
                span: span.source_callsite(),
                owner: self.local_def_id,
                formula: formula_fn_def_id,
            });
        }
        self.env.assume(formula.map_var(PlaceTypeVar::Var));
    }

    /// `use_lemma!(forall(|xs| lemma(args)))`: the lemma's contract at every value of the binders
    /// `xs`, `forall xs. facts(xs) /\ pre(args) ==> post(args)`, assumed from here on. The lemma
    /// is verified for every argument with the facts of its parameter's type and its
    /// precondition, so the formula holds and nothing is checked here. A binder ranges over the
    /// values that have all the facts of its type, which the lemma's own body assumes, as a law's
    /// variable does ([`analyze::Analyzer::emit_pending_laws`]); an argument evaluated before the
    /// use is the closure's capture, read as the closure's field.
    fn type_quantified_lemma_use(
        &mut self,
        closure: DefId,
        closure_args: mir_ty::GenericArgsRef<'tcx>,
        closure_operand: &Operand<'tcx>,
        span: rustc_span::Span,
    ) {
        let quantified =
            analyze::lemma::quantified_use(self.tcx, self.typing_env, closure, closure_args)
                .unwrap_or_else(|(span, msg)| self.tcx.dcx().span_fatal(span, msg));
        let (def_id, generic_args) = (quantified.lemma, quantified.generic_args);
        self.reject_ghost_fn_items_in(generic_args);
        self.record_called_fn(def_id, generic_args);
        let ty = self.callable_ty(def_id, generic_args);
        if self.ctx.pass_options.wants_loop_heads() {
            self.record_called_fn_ty(&ty);
        }
        let fn_ty = match ty {
            rty::Type::Function(fn_ty) if !fn_ty_infers_part(&fn_ty) => fn_ty,
            _ => self.tcx.dcx().span_fatal(
                span,
                format!(
                    "`use_lemma!(forall(..))` needs the contract of `{}` written: a part of it is left \
                     to the solver to infer, which a quantified use cannot assume under its \
                     quantifier (give the lemma `requires` and `ensures`)",
                    self.tcx.def_path_str(def_id)
                ),
            ),
        };
        // rustc's `ClosureArgs::upvar_tys` expects a tuple here too: another type is a bug, and
        // an empty list would only fail later at `upvar_tys[field]`.
        let tupled_upvars_ty = closure_args.as_closure().tupled_upvars_ty();
        let mir_ty::TyKind::Tuple(upvar_tys) = tupled_upvars_ty.kind() else {
            self.tcx.dcx().span_bug(
                span,
                format!(
                    "the tupled upvars type of a closure is a tuple, found `{tupled_upvars_ty}`"
                ),
            )
        };
        let mut binders: Vec<Option<(chc::UserQuantifiedVarId, chc::Sort)>> =
            vec![None; quantified.binders];
        let mut args = IndexVec::<rty::FunctionParamIdx, chc::Term<Var>>::new();
        for (idx, arg) in quantified.args.iter().enumerate() {
            let term = match *arg {
                analyze::lemma::QuantifiedArg::Bound(binder) => {
                    let (var, sort) = binders[binder].get_or_insert_with(|| {
                        let sort = fn_ty.params[rty::FunctionParamIdx::from(idx)].ty.to_sort();
                        let var = self.ctx.generate_user_quantified_var(format!(
                            "a value use_lemma!(forall(..)) binds at {span:?}"
                        ));
                        (var, sort)
                    });
                    chc::Term::UserQuantifiedVar(sort.clone(), *var)
                }
                analyze::lemma::QuantifiedArg::Captured(field) => {
                    let place = closure_operand.place().unwrap_or_else(|| {
                        self.tcx
                            .dcx()
                            .span_fatal(span, "a quantified use's closure with captures is a place")
                    });
                    let field_place = self.tcx.mk_place_field(
                        place,
                        FieldIdx::from_usize(field),
                        upvar_tys[field],
                    );
                    let value = self.operand_refined_type(Operand::Copy(field_place));
                    chc::Term::var(self.env.immut_bind_tmp(value))
                }
            };
            args.push(term);
        }
        let mut ghost_consts = IndexVec::new();
        self.push_ghost_const_args(def_id, generic_args, &mut ghost_consts);
        for value in ghost_consts {
            args.push(chc::Term::var(self.env.immut_bind_tmp(value)));
        }
        let sig = self.tcx.fn_sig(def_id).instantiate_identity();
        let sig = self.tcx.instantiate_bound_regions_with_erased(sig);
        let types = self.ctx.array_length_types(&self.type_builder);
        let facts_tys = self
            .ctx
            .facts_tys_of_params(&types, def_id, generic_args, &fn_ty.params);
        let lengths = self.bind_unknown_lengths(&types);
        let lengths = lengths
            .into_iter()
            .map(|(length, var)| (length, chc::Term::var(var)))
            .collect();
        let payloads = types.enum_payloads();
        let enums = rty::EnumsAtInstance::new(&self.ctx.enum_defs, &payloads);
        let mut vars: Vec<_> = binders.into_iter().flatten().collect();
        let mut fresh = || {
            self.ctx.generate_user_quantified_var(format!(
                "a part of an argument of use_lemma!(forall(..)) at {span:?}"
            ))
        };
        let mut parts = rty::PartVars {
            defs: &self.ctx.enum_defs,
            fresh: &mut fresh,
        };
        let mut pre = fn_ty.precondition_formula(&args.raw, &mut parts);
        for (idx, arg) in quantified.args.iter().enumerate() {
            let idx = rty::FunctionParamIdx::from(idx);
            let model_ty = fn_ty.params[idx].ty.clone().strip_refinement();
            let written = sig.inputs()[idx.index()];
            let has_facts = |facts_ty| {
                !self.may_lack_facts((&types, facts_ty), written, generic_args, &model_ty)
            };
            if matches!(arg, analyze::lemma::QuantifiedArg::Captured(_))
                && facts_tys[idx].as_ref().is_ok_and(has_facts)
            {
                continue;
            }
            let payload = || {
                self.ctx.generate_user_quantified_var(format!(
                    "a payload of a value use_lemma!(forall(..)) binds at {span:?}"
                ))
            };
            let value = args[idx].clone();
            let facts =
                self.ctx
                    .premise_of_param(&facts_tys[idx], &model_ty, value, payload, &enums);
            if let Some((payloads, facts)) = facts {
                vars.extend(payloads);
                pre = facts.subst_quantified(&lengths).and(pre);
            }
        }
        let post = fn_ty.postcondition_formula(&args.raw, chc::Term::tuple(vec![]));
        let mut fact = chc::Formula::forall(vars, pre.implies(post));
        fact.simplify();
        self.env.assume(fact.map_var(PlaceTypeVar::Var));
    }

    /// A call of a lemma's companion in the lemma's own body is its recursive call: the lemma's
    /// variant at the call's actual arguments has to be non-negative and smaller than at the
    /// lemma's parameters on entry, whose values are the analysis's own. The companion carries the
    /// variant (`#[thrust::lemma_variant_obligation]`) as a logic function of all the lemma's
    /// parameters, which is taken at their values on entry and at the call's arguments. The lemma
    /// then terminates, since the variant decreases along every chain of recursive calls and is
    /// never negative.
    fn check_lemma_variant(
        &mut self,
        companion: DefId,
        companion_generic_args: mir_ty::GenericArgsRef<'tcx>,
        args: &[rustc_span::source_map::Spanned<Operand<'tcx>>],
        outer_fn_param_vars: &BTreeMap<rty::FunctionParamIdx, Var>,
    ) {
        let (variant_def_id, variant_args) = self
            .ctx
            .lemma_variant_of(companion)
            .expect("the companion of a lemma with a variant has a variant");
        // The variant is written over the lemma's generics; the call gives them.
        let variant_args =
            mir_ty::EarlyBinder::bind(variant_args).instantiate(self.tcx, companion_generic_args);
        let variant_fn = self
            .ctx
            .formula_fn_with_args(
                variant_def_id.expect_local(),
                variant_args,
                self.type_builder.owner_fn_id(),
            )
            .expect("the variant is a formula function");
        let analyze::annot_fn::FormulaFnBody::Term(variant) = variant_fn.body() else {
            panic!("a variant is a term");
        };
        // The variant takes every parameter of the lemma, in order.
        let at_entry = variant.clone().map_var(|idx| outer_fn_param_vars[&idx]);
        let arg_vars: IndexVec<rty::FunctionParamIdx, Var> = variant_fn
            .params()
            .indices()
            .map(|idx| {
                let arg = self.operand_refined_type(args[idx.index()].node.clone());
                self.env.immut_bind_tmp(arg)
            })
            .collect();
        let at_args = variant.clone().map_var(|idx| arg_vars[idx]);
        let non_negative = chc::Atom::new(
            chc::KnownPred::LESS_THAN_OR_EQUAL.into(),
            vec![chc::Term::int(0), at_entry.clone()],
        );
        let smaller = chc::Atom::new(chc::KnownPred::LESS_THAN.into(), vec![at_args, at_entry]);
        self.check_formula(chc::Formula::Atom(non_negative).and(chc::Formula::Atom(smaller)));
    }

    /// The local of the function's parameter `param_name` and the variable holding its value on
    /// entry, which `old!(param_name)` names; `not_a_param` is the error if there is no such
    /// parameter.
    fn entry_value_of_param(
        &self,
        param_name: rustc_span::symbol::Ident,
        span: rustc_span::Span,
        not_a_param: String,
        outer_fn_param_vars: &BTreeMap<rty::FunctionParamIdx, Var>,
    ) -> (Local, Var) {
        let local = function_param_local_of_name(self.tcx, &self.body, param_name)
            .unwrap_or_else(|| self.tcx.dcx().span_fatal(span, not_a_param));
        let entry = outer_fn_param_vars[&analyze::function_param_of_local(local)];
        (local, entry)
    }

    /// The values of the variables the parameters of a formula over live variables name, each
    /// the binding its name stands for in `scope`. A parameter written `old!(x)` (a
    /// `proof_assert!`'s) is the entry value of the function's parameter `x`.
    fn formula_vars(
        &mut self,
        what: &str,
        formula_fn_def_id: DefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        formula_fn: &FormulaFn<'tcx>,
        source_info: mir::SourceInfo,
        outer_fn_param_vars: &BTreeMap<rty::FunctionParamIdx, Var>,
    ) -> IndexVec<rty::FunctionParamIdx, Var> {
        let mir::SourceInfo { span, scope } = source_info;
        let sig = self
            .tcx
            .fn_sig(formula_fn_def_id)
            .instantiate(self.tcx, generic_args);
        let written_sig = self.tcx.instantiate_bound_regions_with_erased(sig);
        formula_fn
            .params()
            .indices()
            .zip(written_sig.inputs())
            .map(|(idx, written_input_ty)| {
                let ident =
                    formula_fn.param_idents()[idx].expect("formula parameters must be named");
                if let Some(param_name) = analyze::annot_fn::entry_value_param_name(ident) {
                    let (local, entry) = self.entry_value_of_param(
                        param_name,
                        span,
                        format!(
                            "{what} refers to `old!({param_name})`, but `{param_name}` \
                             is not a parameter of the function"
                        ),
                        outer_fn_param_vars,
                    );
                    let operand = Operand::Copy(local.into());
                    self.check_spec_param_ty(
                        what,
                        span,
                        rustc_span::Symbol::intern(&format!("old!({param_name})")),
                        *written_input_ty,
                        &operand,
                    );
                    return entry;
                }
                let name = analyze::annot_fn::lifted_param_source_name(ident);
                let operand = self.operand_of_name_in(name, scope).unwrap_or_else(|| {
                    self.tcx.dcx().span_fatal(
                        span,
                        format!("{what} refers to `{name}`, which is not a live variable here"),
                    )
                });
                self.check_spec_param_ty(what, span, name.name, *written_input_ty, &operand);
                let arg = self.operand_refined_type(operand);
                self.env.immut_bind_tmp(arg)
            })
            .collect()
    }

    /// Stops unless `written_input_ty`, the type of the formula function's parameter that names
    /// the live variable `name`, is the type of `operand`, the variable's value here.
    fn check_spec_param_ty(
        &self,
        what: &str,
        span: rustc_span::Span,
        name: rustc_span::Symbol,
        written_input_ty: mir_ty::Ty<'tcx>,
        operand: &Operand<'tcx>,
    ) {
        let written_ty = analyze::local_def::spec_param_written_ty(self.ctx, written_input_ty);
        let actual_ty = operand.ty(&self.local_decls, self.tcx);
        if let Some((written, actual)) = analyze::local_def::spec_param_mismatch(
            self.ctx,
            self.local_def_id,
            written_ty,
            actual_ty,
        ) {
            self.tcx.dcx().span_fatal(
                span,
                format!(
                    "{what} gives `{name}` the type `{written}`, but it has the type `{actual}` \
                     here"
                ),
            );
        }
    }

    /// The goal that `formula` holds in the current environment.
    fn check_formula(&mut self, formula: chc::Formula<Var>) {
        let mut builder = self.env.build_clause();
        let goal = rty::Refinement::from(formula.map_var(rty::RefinedTypeVar::Free));
        let clauses = builder.with_value_var(&rty::Type::<Var>::unit()).head(goal);
        self.ctx.extend_clauses(clauses);
    }

    /// Types the introduction of a ghost value as a call to the function the ghost term
    /// denotes: one from the live variables it names to a value refined by the term.
    fn type_ghost_value(
        &mut self,
        formula_fn_def_id: DefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        formula_fn: FormulaFn<'tcx>,
        ghost_ty: mir_ty::Ty<'tcx>,
        expected: &rty::RefinedType<Var>,
        span: rustc_span::Span,
    ) {
        let (value_ty, param_tys) = formula_fn
            .params()
            .raw
            .split_first()
            .expect("ghost formula function takes the ghost value as its first parameter");
        let mut params: IndexVec<_, _> = param_tys
            .iter()
            .map(|ty| self.type_builder.build(*ty).vacuous())
            .collect();
        if params.is_empty() {
            // elaboration: we need at least one predicate variable in parameter
            params.push(rty::RefinedType::unrefined(rty::Type::unit()).vacuous());
        }
        let mut value_rty = self.type_builder.build(*value_ty).vacuous();
        value_rty.refinement.push_conj(formula_fn.to_refinement());
        // The term itself is logical: model arithmetic is unbounded, so the integers in a value
        // made from it are required here to have the facts its type states of them, as an
        // unchecked subtraction is.
        let value_ty = value_rty.ty.clone().strip_refinement();
        let terminator_span = self.body.basic_blocks[self.basic_block]
            .terminator()
            .source_info
            .span;
        let checks = self.value_fact_checks(&value_ty, "a ghost term", terminator_span);
        let term_check = (!checks.is_top()).then(|| (params.clone(), formula_fn.to_refinement()));
        let func_ty = rty::FunctionType::new(params.clone(), value_rty);
        let (args, arg_tys) =
            self.ghost_term_args("ghost!", formula_fn_def_id, generic_args, &formula_fn, span);
        self.check_array_lengths(
            params.clone(),
            (args.clone(), arg_tys.clone()),
            ghost_ty,
            &formula_fn,
            formula_fn.to_refinement(),
            self.ctx
                .written_ghost_term(formula_fn_def_id.expect_local())
                .span,
        );

        if let Some((params, term)) = term_check {
            let clauses = self.check_ghost_term(
                params,
                args.clone(),
                &value_ty,
                term,
                checks.map_free_var(|v| match v {}),
            );
            self.ctx.extend_clauses(clauses);
        }
        self.check_facts_beyond_binding(
            params,
            (args.clone(), arg_tys),
            &value_ty,
            ghost_ty,
            &formula_fn,
            formula_fn.to_refinement(),
        );
        let clauses = self.relate_fn_sub_type(func_ty, args, expected.clone());
        self.ctx.extend_clauses(clauses);
    }

    /// A variable of the value of `ct`, the length of an array: the function's ghost argument for a
    /// const parameter ([`analyze::ghost_const`]), or any where there is none, so what is checked with
    /// it holds for that of each caller.
    fn array_length_var(&mut self, ct: mir_ty::Const<'tcx>) -> Var {
        let ghost_arg = analyze::ghost_const::ghost_local(self.ctx(), self.analysis_key, ct)
            .filter(|local| self.is_defined(*local));
        let len = match ghost_arg {
            Some(local) => self.place_type(&mir::Place::from(local)),
            None => self.unknown_value_ty(self.tcx.types.usize),
        };
        self.env.immut_bind_tmp(len.into())
    }

    /// The goals that a ghost term's or a chosen value, stated by `term` over `args`, has
    /// the length of each array in the type `ghost_ty` it is made at. Its model has no lengths, and
    /// what is proved of a value of that type, by a law of `T` at `[X; N]` for instance, may rest on
    /// them. The arguments have those of their own types: a run's values do, and a ghost was
    /// checked here. The length `N` of a const parameter is the function's ghost argument for it
    /// ([`analyze::ghost_const`]), and where there is none a variable: the goals hold for every
    /// value of it, so for that of each caller, and an argument has the length for the same one.
    fn check_array_lengths(
        &mut self,
        mut params: IndexVec<rty::FunctionParamIdx, rty::RefinedType<rty::FunctionParamIdx>>,
        (mut args, arg_tys): GhostTermArgs<'tcx>,
        ghost_ty: mir_ty::Ty<'tcx>,
        formula_fn: &FormulaFn<'tcx>,
        term: rty::Refinement<rty::FunctionParamIdx>,
        span: rustc_span::Span,
    ) {
        let types = self.ctx.array_length_types(&self.type_builder);
        let Some(value_ty) = types.build(ghost_ty) else {
            self.tcx.dcx().span_fatal(
                span,
                format!(
                    "a value of type `{ghost_ty}`: its model has another sort at an array than the \
                     array's model, so the array's length cannot be checked"
                ),
            )
        };
        let arg_tys: Vec<_> = arg_tys.into_iter().map(|ty| types.build(ty)).collect();
        let payloads = types.enum_payloads();
        let facts = rty::FactsAtInstance::array_lengths(&self.ctx.enum_defs, &payloads);
        let checks = match facts.checks(&value_ty) {
            Ok(checks) => checks.map_free_var(|v| match v {}),
            Err(recursive) => {
                let checks = ghost_term_checks(&facts, formula_fn, &value_ty, &arg_tys);
                let Some(checks) = checks else {
                    let recursive = recursive.display();
                    let message = if payloads.is_incomplete() {
                        format!(
                            "a value of type `{ghost_ty}`: the lengths of the arrays in the enum \
                             `{recursive}` cannot be checked: the model of its type stands for \
                             two types with arrays of other lengths here, or is nested too deeply"
                        )
                    } else {
                        format!(
                            "a value of type `{ghost_ty}`: the lengths of the arrays in the enum \
                             `{recursive}`, which recurs, cannot be checked; write a ghost! term \
                             that takes such values from variables, or makes them from variables \
                             by constructors and `Seq` operations"
                        )
                    };
                    self.tcx.dcx().span_fatal(span, message)
                };
                checks
            }
        };
        if checks.is_top() {
            return;
        }
        let arg_facts: Vec<_> = arg_tys
            .iter()
            .map(|ty| ty.as_ref().map(|ty| facts.assumed(ty)))
            .collect();
        let (lengths_in_checks, lengths_in_args) =
            self.push_unknown_lengths(&types, &mut params, &mut args);
        for (arg, facts) in args.iter_mut().zip(arg_facts) {
            let Some(facts) = facts else { continue };
            let facts = facts.map_free_var(|v| match v {});
            arg.refinement
                .push_conj(with_lengths(facts, &lengths_in_args));
        }
        let checks = with_lengths(checks, &lengths_in_checks);
        let clauses = self.check_ghost_term(params, args, &value_ty, term, checks);
        self.ctx.extend_clauses(clauses);
    }

    /// The goals that a ghost term's or a chosen value, stated by `term` over `args`, has the facts of
    /// its type `ghost_ty` that neither its binding, of type `binding`, nor
    /// [`Self::check_array_lengths`] asks of it ([`rty::FactsAtInstance::ranges_beyond_binding`]): what
    /// is proved of a value of that type may rest on them, by a law of `T` at `Option<usize>` or by
    /// reading a payload. The arguments are assumed to have the lengths of their arrays and the same
    /// facts of their own types. A run's values do; a ghost may lack them where its type stood for a
    /// type parameter as it was made, and then only these goals are weaker. An enum of which no finite
    /// formula states the facts, and whose parts do not give them, is asked to be in the range of its
    /// type.
    #[allow(clippy::too_many_arguments)]
    fn check_facts_beyond_binding(
        &mut self,
        mut params: IndexVec<rty::FunctionParamIdx, rty::RefinedType<rty::FunctionParamIdx>>,
        (mut args, arg_tys): GhostTermArgs<'tcx>,
        binding: &rty::Type<rty::Closed>,
        ghost_ty: mir_ty::Ty<'tcx>,
        formula_fn: &FormulaFn<'tcx>,
        term: rty::Refinement<rty::FunctionParamIdx>,
    ) {
        let types = self.ctx.array_length_types(&self.type_builder);
        let value_ty = types
            .build(ghost_ty)
            .expect("the lengths of the arrays were checked")
            .strip_refinement();
        let arg_tys: Vec<_> = arg_tys.into_iter().map(|ty| types.build(ty)).collect();
        let payloads = types.enum_payloads();
        let enum_defs = &self.ctx.enum_defs;
        let enums = rty::EnumsAtInstance::new(enum_defs, &payloads);
        // What a later call asks of the value has to be known where the value is made.
        let ranges = rty::ranges_beyond_binding(&value_ty, &enums);
        self.ctx.register_type_ranges(ranges, &enums);

        let facts =
            rty::FactsAtInstance::ranges_beyond_binding(enum_defs, &payloads, &value_ty, binding);
        let checks = match facts.checks(&value_ty) {
            Ok(checks) => checks.map_free_var(|v| match v {}),
            Err(_) => {
                ghost_term_checks(&facts, formula_fn, &value_ty, &arg_tys).unwrap_or_else(|| {
                    let (checks, ranges) = facts.checks_in_ranges(&value_ty);
                    self.ctx.register_type_ranges(ranges, &enums);
                    checks.map_free_var(|v| match v {})
                })
            }
        };
        if checks.is_top() {
            return;
        }
        let lengths = rty::FactsAtInstance::array_lengths(enum_defs, &payloads);
        let arg_facts: Vec<_> = args
            .iter()
            .zip(&arg_tys)
            .map(|(arg, ty)| {
                let binding = arg.ty.clone().strip_refinement();
                let ty = ty.as_ref().unwrap_or(&binding);
                let ranges =
                    rty::FactsAtInstance::ranges_beyond_binding(enum_defs, &payloads, ty, &binding);
                let mut facts = lengths.assumed(ty);
                facts.push_conj(ranges.assumed(ty));
                facts
            })
            .collect();
        let (lengths_in_checks, lengths_in_args) =
            self.push_unknown_lengths(&types, &mut params, &mut args);
        for (arg, facts) in args.iter_mut().zip(arg_facts) {
            let facts = facts.map_free_var(|v| match v {});
            arg.refinement
                .push_conj(with_lengths(facts, &lengths_in_args));
        }
        let checks = with_lengths(checks, &lengths_in_checks);
        let clauses = self.check_ghost_term(params, args, &value_ty, term, checks);
        self.ctx.extend_clauses(clauses);
    }

    /// The values of the live variables a ghost term names, its parameters after the value.
    fn ghost_term_args(
        &mut self,
        what: &str,
        formula_fn_def_id: DefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        formula_fn: &FormulaFn<'tcx>,
        span: rustc_span::Span,
    ) -> GhostTermArgs<'tcx> {
        let sig = self
            .tcx
            .fn_sig(formula_fn_def_id)
            .instantiate(self.tcx, generic_args);
        let written_sig = self.tcx.instantiate_bound_regions_with_erased(sig);
        formula_fn
            .param_idents()
            .iter()
            .zip(written_sig.inputs())
            .skip(1)
            .map(|(ident, written_input_ty)| {
                let ident = ident.expect("ghost term parameters must be named");
                let name = analyze::annot_fn::lifted_param_source_name(ident);
                let operand = self.operand_of_name(name).unwrap_or_else(|| {
                    self.tcx.dcx().fatal(format!(
                        "{what} refers to `{name}`, which is not a live variable here"
                    ))
                });
                self.check_spec_param_ty(what, span, name.name, *written_input_ty, &operand);
                let ty = operand.ty(&self.local_decls, self.tcx);
                (self.operand_refined_type(operand), ty)
            })
            .unzip()
    }

    /// `choose!`: checks that the formula holds here, as `proof_assert!` does, and types the value
    /// as a witness of it: refined by the body of the formula's `exists` at the value
    /// ([`FormulaFn::to_witnessed_refinement`]), as Dafny's `:|` names a witness it has checked to
    /// exist and Flux unpacks an existential into a fresh variable. The value is bound with that
    /// refinement, not through an unknown, so every later clause has it as a premise. It is also
    /// checked that every value the body admits has the facts its type states, as a ghost term is.
    fn type_chosen_value(
        &mut self,
        formula_fn_def_id: DefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        formula_fn: FormulaFn<'tcx>,
        ghost_ty: mir_ty::Ty<'tcx>,
        span: rustc_span::Span,
    ) -> rty::RefinedType<Var> {
        let (value_ty, param_tys) = formula_fn
            .params()
            .raw
            .split_first()
            .expect("choose! formula function takes the value as its first parameter");
        let mut params: IndexVec<_, _> = param_tys
            .iter()
            .map(|ty| self.type_builder.build(*ty).vacuous())
            .collect();
        if params.is_empty() {
            // elaboration: we need at least one predicate variable in parameter
            params.push(rty::RefinedType::unrefined(rty::Type::unit()).vacuous());
        }
        let (args, arg_tys) = self.ghost_term_args(
            "choose!",
            formula_fn_def_id,
            generic_args,
            &formula_fn,
            span,
        );
        let vars: IndexVec<rty::FunctionParamIdx, Var> = args
            .iter()
            .map(|arg| self.env.immut_bind_tmp(arg.clone()))
            .collect();
        let goal = formula_fn
            .formula()
            .clone()
            .map_var(|idx| vars[rty::FunctionParamIdx::from(idx.as_usize() - 1)]);
        self.check_formula(goal);

        let value_ty = self.type_builder.build(*value_ty).ty.strip_refinement();
        let checks = self.value_fact_checks(&value_ty, "a chosen value", span);
        let witnessed = formula_fn.to_witnessed_refinement();
        self.check_array_lengths(
            params.clone(),
            (args.clone(), arg_tys.clone()),
            ghost_ty,
            &formula_fn,
            witnessed.clone(),
            self.ctx
                .written_ghost_term(formula_fn_def_id.expect_local())
                .span,
        );
        if !checks.is_top() {
            let clauses = self.check_ghost_term(
                params.clone(),
                args.clone(),
                &value_ty,
                witnessed.clone(),
                checks.map_free_var(|v| match v {}),
            );
            self.ctx.extend_clauses(clauses);
        }
        self.check_facts_beyond_binding(
            params,
            (args, arg_tys),
            &value_ty,
            ghost_ty,
            &formula_fn,
            witnessed.clone(),
        );

        let value = rty::RefinedType::new(value_ty.vacuous(), witnessed);
        self.with_type_facts(value.subst_var(|idx| chc::Term::var(vars[idx])))
    }

    /// The facts of `value_ty` to check of a ghost term or a chosen value (`what`); stops when
    /// they cannot be stated.
    fn value_fact_checks(
        &self,
        value_ty: &rty::Type<rty::Closed>,
        what: &str,
        span: rustc_span::Span,
    ) -> rty::Formula<rty::RefinedTypeVar<rty::Closed>> {
        rty::type_fact_checks(value_ty, &self.ctx.enum_defs).unwrap_or_else(|ty| {
            self.tcx.dcx().span_fatal(
                span,
                format!(
                    "{what} of type {}: the ranges of the integers a recursive enum holds cannot \
                     be checked",
                    ty.display()
                ),
            )
        })
    }

    /// `value` with the facts of its type in its refinement, as a binding takes them; a value of a
    /// singleton sort has no clause variable, so the refinement refers to the sort's only value.
    fn with_type_facts(&self, mut value: rty::RefinedType<Var>) -> rty::RefinedType<Var> {
        value.refinement = value.formula_with(Some(&self.ctx.enum_defs));
        let sort = value.ty.to_sort();
        if sort.is_singleton() {
            value.refinement = value
                .refinement
                .subst_value_var(|| chc::Term::default_for(&sort));
        }
        value
    }

    /// `slice`, a pointer coerced from the type `source_ty`, with the length that `source_ty` gives
    /// when it points to an array: the type of the slice does not keep it.
    fn with_unsized_array_len(&self, slice: PlaceType, source_ty: mir_ty::Ty<'tcx>) -> PlaceType {
        let source_ty = self.type_builder.build(source_ty).ty;
        let source_elem = source_ty.as_pointer().map(|pointer| &pointer.elem.ty);
        let Some(&rty::Type::Seq {
            fixed_len: Some(len),
            ..
        }) = source_elem
        else {
            return slice;
        };
        let mut builder = PlaceTypeBuilder::default();
        let (ty, term) = builder.subsume(slice);
        let kind = ty.as_pointer().expect("a pointer to a slice").kind;
        builder.push_formula(rty::seq_len_atom(len, kind.deref_term(term.clone())));
        builder.build(ty, term)
    }

    fn elaborate_place(&self, place: &mir::Place<'tcx>) -> mir::Place<'tcx> {
        let mut projection = Vec::new();
        if self.is_mut_local(place.local) {
            projection.push(mir::PlaceElem::Deref);
        }
        let mut base = mir::PlaceTy::from_ty(self.local_decls[place.local].ty);
        for elem in place.projection {
            // A struct that the model lowering makes transparent has no projection to make:
            // its live field is the value itself, so the access is the identity.
            let is_live_field = matches!(elem, mir::PlaceElem::Field(idx, _)
                if base.variant_index.is_none()
                    && self.type_builder.transparent_field(base.ty) == Some(idx.as_usize()));
            base = base.projection_ty(self.tcx, elem);
            if is_live_field {
                continue;
            }
            projection.push(elem);
            // elaboration: all fields are boxed
            if matches!(elem, mir::PlaceElem::Field { .. }) {
                projection.push(mir::PlaceElem::Deref);
            }
        }

        let mut p = *place;
        p.projection = self.tcx.mk_place_elems(&projection);
        p
    }

    /// The type of `place`, which is the one value of its sort if it lies in a field that the
    /// model lowering leaves out of a transparent struct.
    fn place_type(&self, place: &mir::Place<'tcx>) -> PlaceType {
        let mut base = mir::PlaceTy::from_ty(self.local_decls[place.local].ty);
        for elem in place.projection {
            let is_omitted_field = matches!(elem, mir::PlaceElem::Field(idx, _)
                if base.variant_index.is_none()
                    && self
                        .type_builder
                        .transparent_field(base.ty)
                        .is_some_and(|live| live != idx.as_usize()));
            if is_omitted_field {
                let ty = self
                    .type_builder
                    .build(place.ty(&self.local_decls, self.tcx).ty)
                    .ty;
                let term = chc::Term::default_for(&ty.to_sort());
                return PlaceType::with_ty_and_term(ty.vacuous(), term);
            }
            base = base.projection_ty(self.tcx, elem);
        }
        self.env.place_type(self.elaborate_place(place))
    }

    /// Stops at a cast to a function pointer whose source Thrust cannot relate to the pointer's
    /// function type: a closure, or a function item that is not a constant operand.
    fn reject_unsupported_fn_pointer_cast(&self, rvalue: &Rvalue<'tcx>, span: rustc_span::Span) {
        use mir_ty::adjustment::PointerCoercion;
        let Rvalue::Cast(mir::CastKind::PointerCoercion(coercion, _), operand, _) = rvalue else {
            return;
        };
        let message = match coercion {
            PointerCoercion::ClosureFnPointer(_) => {
                "a closure coerced to a function pointer is not supported; call the closure \
                 directly or pass it as a generic `F: Fn(..)`"
            }
            PointerCoercion::ReifyFnPointer if operand.const_fn_def().is_none() => {
                "a function pointer made from a function item held in a variable is not \
                 supported; coerce the function item directly"
            }
            _ => return,
        };
        self.tcx.dcx().span_fatal(span, message);
    }

    /// Stops at a statement that would read the value of a raw pointer or a trait object, whose
    /// model carries no information (`rty::Type::Opaque`): dereferencing, comparing, casting or
    /// taking one. They are not supported; reading the null model would make any two values equal.
    fn check_opaque_use(
        &self,
        lhs: &mir::Place<'tcx>,
        rvalue: &Rvalue<'tcx>,
        span: rustc_span::Span,
    ) {
        let is_opaque = |ty: mir_ty::Ty<'tcx>| {
            ty.is_raw_ptr() || ty.is_fn_ptr() || matches!(ty.kind(), mir_ty::TyKind::Dynamic(..))
        };
        let derefs_raw_pointer = |place: &mir::Place<'tcx>| {
            place.iter_projections().any(|(base, elem)| {
                elem == mir::ProjectionElem::Deref
                    && base.ty(&self.local_decls, self.tcx).ty.is_raw_ptr()
            })
        };
        let mut places: Vec<mir::Place<'tcx>> = vec![*lhs];
        let what = match rvalue {
            Rvalue::BinaryOp(_, operands)
                if is_opaque(operands.0.ty(&self.local_decls, self.tcx)) =>
            {
                Some("comparing or computing with a raw or function pointer")
            }
            Rvalue::Cast(_, operand, _) if operand.ty(&self.local_decls, self.tcx).is_raw_ptr() => {
                Some("casting a raw pointer")
            }
            Rvalue::RawPtr(..) => Some("taking a raw pointer"),
            Rvalue::Use(operand) | Rvalue::Cast(_, operand, _) | Rvalue::UnaryOp(_, operand) => {
                places.extend(operand.place());
                None
            }
            Rvalue::Ref(_, _, place)
            | Rvalue::Discriminant(place)
            | Rvalue::CopyForDeref(place) => {
                places.push(*place);
                None
            }
            _ => None,
        };
        let what = what.or_else(|| {
            places
                .iter()
                .any(derefs_raw_pointer)
                .then_some("dereferencing a raw pointer")
        });
        if let Some(what) = what {
            self.tcx.dcx().span_fatal(
                span,
                format!("thrust: {what} is not supported: its model carries no information"),
            );
        }
    }

    fn elaborate_place_for_borrow(&self, place: &mir::Place<'tcx>) -> mir::Place<'tcx> {
        let mut place = self.elaborate_place(place);
        assert!(place.projection.last() == Some(&mir::ProjectionElem::Deref));
        place.projection = self
            .tcx
            .mk_place_elems(&place.projection.as_slice()[..place.projection.len() - 1]);
        place
    }

    fn assign_to_local(&mut self, local: Local, rvalue: mir::Rvalue<'tcx>) {
        let local_ty = self.env.local_type(local);
        let rvalue_ty = self.rvalue_type(rvalue);
        let expected = &local_ty
            .ty
            .as_pointer()
            .expect("assignment through a pointer")
            .elem;
        let clauses = self
            .env
            .relate_sub_refined_type(&rvalue_ty.clone().into(), expected);
        self.ctx.extend_clauses(clauses);
        if !rvalue_ty.ty.to_sort().is_singleton() {
            let mut builder = PlaceTypeBuilder::default();
            let (_, local_term) = builder.subsume(local_ty);
            let (_, rvalue_term) = builder.subsume(rvalue_ty);
            builder.push_formula(local_term.mut_final().equal_to(rvalue_term));
            let assumption = builder.build_assumption();
            self.env.assume(assumption);
        }
    }

    /// The parts `moved_out` of the local went with their moves, as a move consumes ownership in
    /// RustHornBelt and Creusot resolves per move path: only what is left is resolved, but for the
    /// ghosts in it ([`TypeBuilder::ghost_parts`]).
    /// A local without a value, live only for a drop that its drop flag skips, resolves nothing.
    ///
    /// A proof resolves only a `&mut` that its body borrows, whose final value is the body's to
    /// choose; what it is given ranges over unresolved values too (see [`Self::in_proof`]).
    fn drop_local(&mut self, local: Local, moved_out: MovedOut) {
        if self.in_proof && !self.is_borrowed_in_body(local) {
            return;
        }
        if !self.env.contains_local(local) {
            return;
        }
        if moved_out.is_empty() {
            let ghosts = self.type_builder.ghost_parts(self.local_decls[local].ty);
            self.env.drop_local(local, &ghosts);
            return;
        }
        self.drop_remaining(local.into(), &moved_out);
    }

    /// Whether `local` holds a `&mut` whose final value is a variable the analysis made for a borrow
    /// in this proof: all it gets is borrows, operands read as reborrows, and borrows of an element.
    /// A parameter and the result of a lemma are given to the proof instead.
    fn is_borrowed_in_body(&self, local: Local) -> bool {
        let is_borrow = |rvalue: &Rvalue<'tcx>| match rvalue {
            Rvalue::Ref(_, mir::BorrowKind::Mut { .. }, _) => true,
            Rvalue::Use(operand) | Rvalue::Cast(_, operand, _) => {
                visitor::reborrowed_referent(self.tcx, &self.local_decls, operand).is_some()
            }
            _ => false,
        };
        let blocks = &self.body.basic_blocks;
        let assigned = blocks
            .iter()
            .flat_map(|data| &data.statements)
            .filter_map(|statement| statement.kind.as_assign())
            .filter(|(place, _)| place.as_local() == Some(local))
            .map(|(_, rvalue)| is_borrow(rvalue));
        let returned = blocks
            .iter()
            .filter_map(|data| match &data.terminator().kind {
                TerminatorKind::Call {
                    func, destination, ..
                } if destination.as_local() == Some(local) => {
                    let is_borrow = reconstruct_slice_indexing::is_element_borrow(self.tcx, func);
                    Some(is_borrow)
                }
                _ => None,
            });
        let mut borrows = assigned.chain(returned).peekable();
        local.index() > self.body.arg_count
            && borrows.peek().is_some()
            && borrows.all(|is_borrow| is_borrow)
    }

    /// Drops what is left of `place` once the parts `moved_out` (field paths from `place`) went
    /// out of it, field by field down to the moved parts. A value that is not a tuple in the
    /// logic is not split, and nothing of it is resolved.
    fn drop_remaining(&mut self, place: mir::Place<'tcx>, moved_out: &[Vec<FieldIdx>]) {
        if moved_out.iter().any(|part| part.is_empty()) {
            return;
        }
        let ty = place.ty(&self.local_decls, self.tcx).ty;
        if moved_out.is_empty() {
            let ghosts = self.type_builder.ghost_parts(ty);
            let place = self.elaborate_place(&place);
            self.env.drop_place(place, &ghosts);
            return;
        }
        let Some(field_tys) = self.type_builder.tuple_fields(ty) else {
            return;
        };
        for (idx, field_ty) in field_tys.into_iter().enumerate() {
            let idx = FieldIdx::from_usize(idx);
            let rest: Vec<_> = moved_out
                .iter()
                .filter(|part| part[0] == idx)
                .map(|part| part[1..].to_vec())
                .collect();
            let field = self.tcx.mk_place_field(place, idx, field_ty);
            self.drop_remaining(field, &rest);
        }
    }

    /// Types the calls of the crate's destructors that dropping `place` runs, as its drop glue
    /// runs them through one `&mut`: `Drop::drop` of the value, then the drop glue of each field
    /// in declaration order. Each destructor is a call, whose precondition is `true` (D57) and
    /// whose postcondition gives the value that the structural drop after it resolves. A
    /// `MutexGuard` is released where the glue drops it ([`Self::release_guards`]).
    fn call_destructors(&mut self, place: mir::Place<'tcx>) {
        let ty = place.ty(&self.local_decls, self.tcx).ty;
        if !analyze::drop_runs_local_destructor(self.tcx, self.typing_env, ty) {
            self.release_guards(place);
            return;
        }
        let glue = self.borrow_to_temp(place, ty);
        self.call_destructors_through(glue, ty);
    }

    /// Runs the drop glue of `*glue`, a `&mut` of `ty` that this consumes.
    fn call_destructors_through(&mut self, glue: Local, ty: mir_ty::Ty<'tcx>) {
        let target = self.tcx.mk_place_deref(glue.into());
        let mut glue = glue;
        if let Some(dtor) = analyze::local_destructor(self.tcx, ty) {
            let arg = self.borrow_to_temp(target, ty);
            self.call_destructor(dtor, ty, arg);
            glue = self.rebind_temp(glue);
        }
        if analyze::drop_of_parts_runs_local_destructor(self.tcx, self.typing_env, ty) {
            let target = self.tcx.mk_place_deref(glue.into());
            for (idx, field_ty) in self.dropped_fields(ty).into_iter().enumerate() {
                let field = self
                    .tcx
                    .mk_place_field(target, FieldIdx::from_usize(idx), field_ty);
                if !analyze::drop_runs_local_destructor(self.tcx, self.typing_env, field_ty) {
                    self.release_guards(field);
                    continue;
                }
                let field_glue = self.borrow_to_temp(field, field_ty);
                self.call_destructors_through(field_glue, field_ty);
            }
        } else {
            self.release_guards(self.tcx.mk_place_deref(glue.into()));
        }
        self.env.drop_local(glue, &[]);
    }

    /// The fields that the drop glue of `ty` drops after its destructor.
    fn dropped_fields(&self, ty: mir_ty::Ty<'tcx>) -> Vec<mir_ty::Ty<'tcx>> {
        match ty.kind() {
            mir_ty::TyKind::Tuple(tys) => tys.to_vec(),
            mir_ty::TyKind::Adt(adt, _) if adt.is_struct() && adt.did().is_local() => {
                analyze::field_tys(self.tcx, self.typing_env, ty).expect("a struct")
            }
            _ => unimplemented!(
                "dropping a value of `{ty}` runs a destructor of the crate inside a value that \
                 is not a tuple or a struct of the crate"
            ),
        }
    }

    /// A new local holding `&mut place`, which is never dropped on its own.
    fn borrow_to_temp(&mut self, place: mir::Place<'tcx>, ty: mir_ty::Ty<'tcx>) -> Local {
        let region = mir_ty::Region::new_from_kind(self.tcx, mir_ty::RegionKind::ReErased);
        let ref_ty = mir_ty::Ty::new_mut_ref(self.tcx, region, ty);
        let local = self
            .local_decls
            .push(mir::LocalDecl::new(ref_ty, rustc_span::DUMMY_SP).immutable());
        let rty = self.borrow_place_(place, ty);
        self.bind_local(local, rty);
        local
    }

    /// Moves `local` into a new local, whose binding spells out the value again, so that a part
    /// of it can be borrowed after the whole was.
    fn rebind_temp(&mut self, local: Local) -> Local {
        let decl =
            mir::LocalDecl::new(self.local_decls[local].ty, rustc_span::DUMMY_SP).immutable();
        let new_local = self.local_decls.push(decl);
        let rty = self.operand_refined_type(Operand::Move(local.into()));
        self.bind_local(new_local, rty);
        new_local
    }

    fn call_destructor(&mut self, dtor: DefId, ty: mir_ty::Ty<'tcx>, arg: Local) {
        let mir_ty::TyKind::Adt(_, args) = ty.kind() else {
            unreachable!("a destructor of a type that is not an ADT")
        };
        // A `Drop` impl has the generics of its ADT, so the ADT's arguments instantiate it.
        let func = analyze::fn_operand(self.tcx, dtor, args, rustc_span::DUMMY_SP);
        tracing::info!(?dtor, ?ty, "destructor called");
        let unit = self.tcx.types.unit;
        let ret_local = self
            .local_decls
            .push(mir::LocalDecl::new(unit, rustc_span::DUMMY_SP).immutable());
        let ret = self
            .type_builder
            .for_template(&mut self.ctx)
            .with_scope(&self.env)
            .build_refined(unit);
        let ret = self.type_call(func, [Operand::Move(arg.into())], ret_local, ret);
        self.bind_local(ret_local, ret);
    }

    /// Schedules `local` to be implicitly dropped after this block's terminator,
    /// in addition to the liveness-derived drop points.
    fn drop_after_terminator(&mut self, local: Local) {
        self.drop_points.insert_after_terminator(local);
    }

    fn add_prophecy_var(&mut self, statement_index: usize, ty: mir_ty::Ty<'tcx>) {
        let ty = self.type_builder.build(ty);
        let temp_var = self.env.push_temp_var(ty.vacuous().ty);
        self.prophecy_vars.insert(statement_index, temp_var);
        tracing::debug!(stmt_idx = %statement_index, temp_var = ?temp_var, "add_prophecy_var");
    }

    fn mutable_borrow(
        &mut self,
        statement_index: usize,
        referent: mir::Place<'tcx>,
    ) -> rty::RefinedType<Var> {
        let temp_var = self.prophecy_vars[&statement_index];
        let place = self.elaborate_place_for_borrow(&referent);
        self.env.borrow_place(place, temp_var).into()
    }

    fn borrow_place_(
        &mut self,
        referent: mir::Place<'tcx>,
        prophecy_ty: mir_ty::Ty<'tcx>,
    ) -> rty::RefinedType<Var> {
        let prophecy_ty = self.type_builder.build(prophecy_ty);
        let prophecy = self.env.push_temp_var(prophecy_ty.vacuous().ty);
        let place = self.elaborate_place_for_borrow(&referent);
        self.env.borrow_place(place, prophecy).into()
    }

    fn immut_borrow_place(&self, referent: mir::Place<'tcx>) -> rty::RefinedType<Var> {
        self.place_type(&referent).immut().into()
    }

    #[tracing::instrument(skip(self, lhs, rvalue))]
    fn analyze_assignment(
        &mut self,
        lhs: &mir::Place<'tcx>,
        rvalue: &mir::Rvalue<'tcx>,
        stmt_idx: usize,
    ) {
        if self.is_defined(lhs.local) {
            // assignment
            // ReborrowVisitor must transform every assignment into this form
            assert!(lhs.projection.as_slice() == [mir::PlaceElem::Deref]);
            self.assign_to_local(lhs.local, rvalue.clone());
            return;
        }

        if !lhs.projection.is_empty() {
            // A store into a part of a local that is no parameter of this block: liveness takes
            // such a store for neither a use nor a definition, so nothing reads the local again
            // and the stored value dies here. A store through a `Deref` is a use of the local, so
            // it never reaches this branch.
            assert!(!lhs.is_indirect());
            let ty = lhs.ty(&self.local_decls, self.tcx).ty;
            let local = self
                .local_decls
                .push(mir::LocalDecl::new(ty, rustc_span::DUMMY_SP).immutable());
            let rty = self.rvalue_refined_type(rvalue.clone());
            self.bind_local(local, rty);
            self.drop_local(local, MovedOut::new());
            return;
        }

        // definition
        assert!(lhs.projection.is_empty());

        if let Rvalue::UnaryOp(mir::UnOp::PtrMetadata, operand) = rvalue {
            // Calls to `[T]::len` have already been lowered to this assignment in optimized MIR:
            //
            //     _len = PtrMetadata(copy _slice);
            //
            let operand_mir_ty = operand.ty(&self.local_decls, self.tcx);
            let mir_ty::TyKind::Ref(_, slice_ty, mutability) = operand_mir_ty.kind() else {
                unimplemented!("PtrMetadata for {operand_mir_ty:?}")
            };
            let mir_ty::TyKind::Slice(elem_ty) = slice_ty.kind() else {
                unimplemented!("PtrMetadata for {operand_mir_ty:?}")
            };
            let slice_len = self
                .tcx
                .lang_items()
                .slice_len_fn()
                .expect("slice len lang item is unavailable");
            let args = self.tcx.mk_args(&[(*elem_ty).into()]);
            let func = analyze::fn_operand(self.tcx, slice_len, args, rustc_span::DUMMY_SP);
            let operand = if mutability.is_mut() {
                let place = operand
                    .place()
                    .expect("mutable slice metadata operand must be a place");
                let region = mir_ty::Region::new_from_kind(self.tcx, mir_ty::RegionKind::ReErased);
                let ty = mir_ty::Ty::new_ref(self.tcx, region, *slice_ty, mir_ty::Mutability::Not);
                let local = self
                    .local_decls
                    .push(mir::LocalDecl::new(ty, rustc_span::DUMMY_SP).immutable());
                let rty = self.immut_borrow_place(self.tcx.mk_place_deref(place));
                self.bind_local(local, rty);
                Operand::Copy(local.into())
            } else {
                operand.clone()
            };
            let decl = self.local_decls[lhs.local].clone();
            let mut rty = self
                .type_builder
                .for_template(&mut self.ctx)
                .with_scope(&self.env)
                .build_refined(decl.ty);
            if self.in_proof {
                // A bounds check compares an index with the length, whose range nothing gives here
                // ([`Self::callee_type`]) and the check does not need. It is a goal where another
                // block takes the length for a `usize`.
                rty.ty = rty.ty.without_width();
            }
            let rty = self.type_call(func, [operand], lhs.local, rty);
            self.bind_local(lhs.local, rty);
            return;
        }

        if let Rvalue::Ref(_, mir::BorrowKind::Mut { .. }, referent) = rvalue {
            // mutable borrow
            if referent.projection.iter().any(is_slice_pattern_elem) {
                let span = self.body.basic_blocks[self.basic_block].statements[stmt_idx]
                    .source_info
                    .span;
                self.tcx.dcx().span_fatal(
                    span,
                    "thrust: a mutable borrow into a slice or an array by a slice pattern is not \
                     supported",
                );
            }
            let rty = self.mutable_borrow(stmt_idx, *referent);
            self.bind_local(lhs.local, rty);
            return;
        }

        // new binding
        let rty = self.rvalue_refined_type(rvalue.clone());
        self.bind_local(lhs.local, rty);
    }

    fn terminator_is_drop_call(&self) -> Option<BasicBlock> {
        // XXX: hack
        let term = &self.body.basic_blocks[self.basic_block].terminator().kind;
        if let TerminatorKind::Call { func, target, .. } = term {
            if let Some((def_id, _)) = func.const_fn_def() {
                return (self.tcx.def_path_str(def_id) == "std::ops::Drop::drop")
                    .then(|| target.unwrap());
            }
        }
        None
    }

    /// Whether this block's terminator is a loop-invariant marker call.
    fn terminator_is_invariant_marker(&self) -> Option<BasicBlock> {
        let term = &self.body.basic_blocks[self.basic_block].terminator().kind;
        if let TerminatorKind::Call { func, target, .. } = term {
            if let Some((def_id, _)) = func.const_fn_def() {
                if self.ctx.def_ids().invariant_marker_kind(def_id).is_some() {
                    return Some(target.expect("invariant marker call must have a target"));
                }
            }
        }
        None
    }

    fn analyze_statements(&mut self) {
        for local in self.drop_points.before_statements.clone() {
            tracing::info!(?local, "implicitly dropped before statements");
            self.drop_local(local, MovedOut::new());
        }
        let statements = self.body.basic_blocks[self.basic_block].statements.clone();
        for (stmt_idx, mut stmt) in statements.iter().cloned().enumerate() {
            if stmt_idx == statements.len() - 1 && self.terminator_is_drop_call().is_some() {
                tracing::warn!(%stmt_idx, ?stmt, "skip before std::ops::Drop");
                continue;
            }
            let location = mir::Location {
                block: self.basic_block,
                statement_index: stmt_idx,
            };
            self.check_variants_in_proof(|downcasts| downcasts.visit_statement(&stmt, location));
            self.reborrow_visitor().visit_statement(&mut stmt);
            tracing::debug!(%stmt_idx, ?stmt);
            match &stmt.kind {
                StatementKind::Assign(x) => {
                    let (lhs, rvalue) = &**x;
                    self.check_opaque_use(lhs, rvalue, stmt.source_info.span);
                    self.reject_unsupported_fn_pointer_cast(rvalue, stmt.source_info.span);
                    self.analyze_assignment(lhs, rvalue, stmt_idx);
                }
                StatementKind::Nop
                | StatementKind::StorageLive(_)
                | StatementKind::StorageDead(_) => {}
                _ => unimplemented!("stmt={:?}", stmt.kind),
            }
            for local in self.drop_points.after_statement(stmt_idx).iter() {
                tracing::info!(?local, ?stmt_idx, "implicitly dropped after statement");
                let moved_out = self.drop_points.moved_out(stmt_idx, local);
                self.drop_local(local, moved_out);
            }
        }
    }

    fn elaborated_terminator(&mut self) -> mir::Terminator<'tcx> {
        let mut term = self.body.basic_blocks[self.basic_block]
            .terminator()
            .clone();
        if let Some(target) = self.terminator_is_drop_call() {
            tracing::warn!(?term, "skip std::ops::Drop");
            return mir::Terminator {
                kind: TerminatorKind::Goto { target },
                source_info: term.source_info,
            };
        }
        if let Some(target) = self.terminator_is_invariant_marker() {
            tracing::debug!(?term, "skip invariant marker");
            return mir::Terminator {
                kind: TerminatorKind::Goto { target },
                source_info: term.source_info,
            };
        }
        self.rust_call_visitor().visit_terminator(&mut term);
        self.reborrow_visitor().visit_terminator(&mut term);
        tracing::debug!(term = ?term.kind);
        term
    }

    #[tracing::instrument(skip(self), fields(term = ?term.kind))]
    fn analyze_terminator_binds(
        &mut self,
        term: &mir::Terminator<'tcx>,
        expected_fn: &rty::FunctionType,
        outer_fn_param_vars: &BTreeMap<rty::FunctionParamIdx, Var>,
    ) {
        if let TerminatorKind::Call {
            func,
            args,
            destination,
            ..
        } = &term.kind
        {
            if let Some((callee, callee_args)) = func.const_fn_def() {
                if analyze::lemma::is_own_companion(self.tcx, self.local_def_id, callee) {
                    self.check_lemma_variant(callee, callee_args, args, outer_fn_param_vars);
                }
            }
            let destination = match destination {
                p if p.projection.is_empty() => p.local,
                _ => unimplemented!(),
            };
            if self.is_defined(destination) {
                unimplemented!()
            }

            if let Some((closure, closure_args)) = analyze::lemma::quantified_use_closure(
                func,
                self.ctx.def_ids().lemma_forall_marker(),
            ) {
                self.type_quantified_lemma_use(
                    closure,
                    closure_args,
                    &args[0].node,
                    term.source_info.span,
                );
                self.bind_local(destination, rty::RefinedType::unrefined(rty::Type::unit()));
                return;
            }

            if let Some((marker @ (FormulaMarker::Assert | FormulaMarker::Assume), def_id, args)) =
                formula_marker_call(self.ctx, &self.local_decls, func, args)
            {
                let args = resolve_closure_local_args(
                    self.ctx,
                    &self.body,
                    term.source_info.scope,
                    term.source_info.span,
                    def_id,
                    args,
                );
                register_closure_local_types(
                    self.ctx,
                    def_id,
                    args,
                    self.type_builder.owner_fn_id(),
                );
                let formula_fn = self
                    .ctx
                    .formula_fn_with_args(def_id, args, self.type_builder.owner_fn_id())
                    .expect("marker formula function is not registered");
                self.type_formula_statement(
                    marker,
                    def_id.to_def_id(),
                    args,
                    formula_fn,
                    term.source_info.span,
                    outer_fn_param_vars,
                );
                self.bind_local(destination, rty::RefinedType::unrefined(rty::Type::unit()));
                return;
            }

            if let Some((FormulaMarker::Choose, formula_def_id, generic_args)) =
                formula_marker_call(self.ctx, &self.local_decls, func, args)
            {
                let formula_fn = self
                    .ctx
                    .formula_fn_with_args(
                        formula_def_id,
                        generic_args,
                        self.type_builder.owner_fn_id(),
                    )
                    .expect("choose! formula function is not registered");
                self.ctx.reject_final_value_read(
                    FormulaMarker::Choose,
                    formula_def_id,
                    generic_args,
                    self.type_builder.owner_fn_id(),
                );
                let rty = self.type_chosen_value(
                    formula_def_id.to_def_id(),
                    generic_args,
                    formula_fn,
                    self.local_decls[destination].ty,
                    term.source_info.span,
                );
                self.bind_local(destination, rty);
                return;
            }

            if call_result_direct()
                && destination != mir::RETURN_PLACE
                && matches!(self.builtin_call(func), Some(BuiltinCall::ProofBranch))
            {
                // Bound as a callee's return type is in this mode, without a template.
                self.bind_local(destination, proof_branch_value());
                return;
            }

            if call_result_direct()
                && destination != mir::RETURN_PLACE
                && formula_marker_call(self.ctx, &self.local_decls, func, args).is_none()
                && self.builtin_call(func).is_none()
            {
                let rty = self.type_call_direct(func.clone(), args.iter().map(|a| a.node.clone()));
                let destination_sort = self
                    .type_builder
                    .build(self.local_decls[destination].ty)
                    .ty
                    .to_sort();
                assert_eq!(
                    rty.ty.to_sort(),
                    destination_sort,
                    "the callee's return type has the shape of the destination",
                );
                self.bind_local(destination, rty);
                return;
            }

            let decl = self.local_decls[destination].clone();
            let mut rty = self
                .type_builder
                .for_template(&mut self.ctx)
                .with_scope(&self.env)
                .build_refined(decl.ty);
            if destination == mir::RETURN_PLACE {
                rty.ty = expected_fn
                    .ret
                    .ty
                    .clone()
                    .subst_var(|idx| chc::Term::var(outer_fn_param_vars[&idx]));
            }
            if let Some((FormulaMarker::Ghost, formula_def_id, generic_args)) =
                formula_marker_call(self.ctx, &self.local_decls, func, args)
            {
                let formula_fn = self
                    .ctx
                    .formula_fn_with_args(
                        formula_def_id,
                        generic_args,
                        self.type_builder.owner_fn_id(),
                    )
                    .expect("ghost formula function is not registered");
                self.ctx.reject_final_value_read(
                    FormulaMarker::Ghost,
                    formula_def_id,
                    generic_args,
                    self.type_builder.owner_fn_id(),
                );
                self.type_ghost_value(
                    formula_def_id.to_def_id(),
                    generic_args,
                    formula_fn,
                    decl.ty,
                    &rty,
                    term.source_info.span,
                );
            } else {
                rty = self.type_call(
                    func.clone(),
                    args.clone().iter().map(|a| a.node.clone()),
                    destination,
                    rty,
                );
            }
            self.bind_local(destination, rty);
        }
    }

    #[tracing::instrument(skip(self, expected_fn, outer_fn_param_vars), fields(term = ?term.kind))]
    fn analyze_terminator_goto(
        &mut self,
        term: &mir::Terminator<'tcx>,
        expected_fn: &rty::FunctionType,
        outer_fn_param_vars: &BTreeMap<rty::FunctionParamIdx, Var>,
    ) {
        match &term.kind {
            TerminatorKind::Return => {
                self.type_return(expected_fn, outer_fn_param_vars);
            }
            TerminatorKind::Goto { target } => {
                self.type_goto(*target, outer_fn_param_vars);
            }
            TerminatorKind::SwitchInt { discr, targets } => {
                self.type_switch_int(
                    discr.clone(),
                    targets.clone(),
                    outer_fn_param_vars,
                    |a, target| {
                        for (local, moved_out) in a.drop_points.after_terminator(&target) {
                            tracing::info!(?local, ?target, "implicitly dropped for target");
                            a.drop_local(local, moved_out);
                        }
                    },
                );
            }
            TerminatorKind::Call {
                target: Some(target),
                ..
            } => {
                for (local, moved_out) in self.drop_points.after_terminator(target) {
                    tracing::info!(?local, "implicitly dropped after call");
                    self.drop_local(local, moved_out);
                }
                self.type_goto(*target, outer_fn_param_vars);
            }
            TerminatorKind::Drop { place, target, .. } => {
                if !self.in_proof {
                    self.call_destructors(*place);
                }
                for (local, moved_out) in self.drop_points.after_terminator(target) {
                    tracing::info!(?local, "dropped");
                    self.drop_local(local, moved_out);
                }
                self.type_goto(*target, outer_fn_param_vars);
            }
            TerminatorKind::Assert {
                cond,
                expected,
                target,
                ..
            } => {
                for (local, moved_out) in self.drop_points.after_terminator(target) {
                    tracing::info!(?local, "dropped");
                    self.drop_local(local, moved_out);
                }
                let assert = Checks::Assert.record();
                self.type_operand(
                    cond.clone(),
                    &rty::RefinedType::refined_with_term(
                        rty::Type::bool(),
                        chc::Term::bool(*expected),
                    ),
                );
                drop(assert);
                self.type_goto(*target, outer_fn_param_vars);
            }
            TerminatorKind::UnwindResume {} => {}
            TerminatorKind::Call { target: None, .. } | TerminatorKind::Unreachable {} => {
                // rustc ends a path here where no value goes on: a call whose result type has no
                // values, a value of such a type, or the `otherwise` arm of an exhaustive match. A
                // proof's contract is assumed of every value of the sorts, which are never empty,
                // so in a proof the end must be unreachable in the logic, as Creusot's `absurd`
                // requires.
                self.check_in_proof(PlaceTypeBuilder::default(), chc::Term::bool(false));
            }
            _ => unimplemented!("term={:?}", term.kind),
        }
    }

    // TODO: remove this
    fn alloc_prophecies(&mut self) {
        for (stmt_idx, stmt) in self.body.basic_blocks[self.basic_block]
            .statements
            .clone()
            .iter()
            .enumerate()
        {
            if let Some((p, Rvalue::Ref(_, mir::BorrowKind::Mut { .. }, _))) = stmt.kind.as_assign()
            {
                if !p.projection.is_empty() {
                    unimplemented!();
                }
                // TODO: is it appropriate to use builtin_deref here... maybe we should handle dereferencing logic in `refine`
                let inner_ty = self.local_decls[p.local].ty.builtin_deref(true).unwrap();
                self.add_prophecy_var(stmt_idx, inner_ty);
            }
        }
    }

    fn register_enum_defs(&mut self) {
        self.ctx.register_enum_defs(
            self.local_decls.iter().map(|decl| decl.ty),
            self.type_builder.clone(),
        );
    }
}

impl<'tcx, 'ctx> Analyzer<'tcx, 'ctx> {
    #[tracing::instrument(skip(self, expected_params))]
    fn bind_locals(
        &mut self,
        expected_params: &IndexVec<rty::FunctionParamIdx, rty::RefinedType<rty::FunctionParamIdx>>,
    ) -> BTreeMap<rty::FunctionParamIdx, Var> {
        let mut param_terms = HashMap::<rty::FunctionParamIdx, chc::Term<PlaceTypeVar>>::new();
        // Types can refer to later parameters. Equate their aliases with values after binding all parameters.
        let mut param_aliases = HashMap::new();
        let mut assumption = Assumption::default();

        let mut outer_fn_param_vars = BTreeMap::new();

        let bb_ty = self
            .basic_block_ty_with_precondition(self.basic_block)
            .clone();
        let params = &bb_ty.as_ref().params;
        assert!(!params.is_empty());
        for (param_idx, param_rty) in params.iter_enumerated() {
            let param_ty = &param_rty.ty;
            let param_unrefined_rty =
                rty::RefinedType::unrefined(param_ty.clone().map_var(|idx| {
                    *param_aliases.entry(idx).or_insert_with(|| {
                        let ty = params[idx].ty.clone().strip_refinement().vacuous();
                        self.env.immut_bind_tmp(rty::RefinedType::unrefined(ty))
                    })
                }));
            match bb_ty.param_kind(param_idx) {
                BasicBlockTypeParamKind::Local(local, _) => {
                    if bb_ty.mutbl_of_param(param_idx).unwrap().is_mut()
                        || param_unrefined_rty.ty.is_mut()
                    {
                        self.env.mut_bind(local, param_unrefined_rty);
                    } else {
                        self.env.immut_bind(local, param_unrefined_rty);
                    }
                    let param_sort = param_ty.to_sort();
                    if param_sort.is_singleton() {
                        continue;
                    }

                    let local_ty = self.env.local_type(local);
                    assumption.body.push_conj(
                        local_ty
                            .formula
                            .map_var(|v| v.shift_existential(assumption.existentials.len())),
                    );
                    let term = local_ty
                        .term
                        .map_var(|v| v.shift_existential(assumption.existentials.len()));
                    assumption.existentials.extend(local_ty.existentials);
                    param_terms.insert(param_idx, term);
                }
                BasicBlockTypeParamKind::OuterFnParam(outer_idx) => {
                    let local = analyze::local_of_function_param(outer_idx);
                    let var = self.env.bind_entry_value(local, param_unrefined_rty);
                    param_terms.insert(param_idx, chc::Term::var(var.into()));
                    outer_fn_param_vars.insert(outer_idx, var);

                    // XXX: A user-supplied loop invariant replaces the inferred precondition, so
                    // it no longer carries the relationship between a function's entry argument
                    // (`OuterFnParam`) and its current local, unless it states it by naming both,
                    // the entry value as `old!(x)`. As an ad-hoc workaround for an invariant that
                    // does not, equate them when the local is non-flow, since its representation
                    // cannot change.
                    if !param_ty.to_sort().is_singleton() && self.env.is_non_flow_local(local) {
                        assumption.body.push_conj(
                            chc::Term::var(PlaceTypeVar::Var(var))
                                .equal_to(self.env.local_type(local).term),
                        );
                    }
                }
                BasicBlockTypeParamKind::Captured => {
                    let var = self.env.immut_bind_tmp(param_unrefined_rty);
                    param_terms.insert(param_idx, chc::Term::var(var.into()));
                }
                BasicBlockTypeParamKind::Synthetic => {}
            }
        }

        for (idx, var) in param_aliases {
            assumption.body.push_conj(
                chc::Term::var(PlaceTypeVar::Var(var)).equal_to(param_terms[&idx].clone()),
            );
        }

        // The precondition, which the last parameter carries, may say what its existentials hold.
        let mut names = crate::refine::ExistentialNames::new();
        for (idx, param) in expected_params.iter_enumerated() {
            let rty::Refinement { existentials, body } = param.refinement.clone();
            let base = assumption.existentials.len();
            assumption.body.push_conj(body.subst_var(|v| match v {
                rty::RefinedTypeVar::Value => param_terms[&idx].clone(),
                rty::RefinedTypeVar::Free(v) => param_terms[&v].clone(),
                rty::RefinedTypeVar::Existential(ev) => {
                    chc::Term::var(PlaceTypeVar::Existential(ev + base))
                }
            }));
            assumption.existentials.extend(existentials);
            if Some(idx) == expected_params.last_index() {
                let precondition_names = bb_ty.precondition_names().iter();
                names.extend(precondition_names.map(|(ev, name)| (*ev + base, name.clone())));
            }
        }

        // A name is kept only while the variable holds the value: this block does not write,
        // move or mutably borrow it, and no other variable of its name is in scope.
        names.retain(|_, name| {
            let path = name.downcast_ref::<crate::refine::VarPath>();
            path.is_none_or(|path| {
                !self.block_writes(path.local) && !self.shadowed_in_block(path.local)
            })
        });
        self.env.assume_described(assumption, names);

        outer_fn_param_vars
    }
}

/// The places of a body, and the places whose discriminant it reads.
#[derive(Default)]
struct PlaceCollector<'tcx> {
    places: Vec<mir::Place<'tcx>>,
    discriminants: Vec<mir::Place<'tcx>>,
}

impl<'tcx> Visitor<'tcx> for PlaceCollector<'tcx> {
    fn visit_place(&mut self, place: &mir::Place<'tcx>, _: PlaceContext, _: mir::Location) {
        self.places.push(*place);
    }

    fn visit_rvalue(&mut self, rvalue: &Rvalue<'tcx>, location: mir::Location) {
        if let Rvalue::Discriminant(place) = rvalue {
            self.discriminants.push(*place);
        }
        self.super_rvalue(rvalue, location);
    }
}

impl<'tcx, 'ctx> Analyzer<'tcx, 'ctx> {
    /// The enum places of the body's locals that a place of the body projects into (a field of a
    /// variant, read, written or borrowed) or reads the discriminant of, as the elaborated places
    /// reach them: only those are expanded into their discriminant and fields.
    fn enum_places_to_expand(&self) -> crate::refine::EnumPlacesToExpand {
        use crate::refine::ProjStep;
        let mut collector = PlaceCollector::default();
        collector.visit_body(&self.body);
        let steps = |place: &mir::Place<'tcx>| -> Vec<Option<ProjStep>> {
            self.elaborate_place(place)
                .projection
                .iter()
                .map(|elem| match elem {
                    mir::PlaceElem::Deref => Some(ProjStep::Deref),
                    mir::PlaceElem::Field(idx, _) => Some(ProjStep::Field(idx.as_usize())),
                    mir::PlaceElem::Downcast(_, v) => Some(ProjStep::Downcast(v.as_usize())),
                    _ => None,
                })
                .collect()
        };
        let mut places = crate::refine::EnumPlacesToExpand::new();
        for place in &collector.places {
            let mut prefix = Vec::new();
            for step in steps(place) {
                let Some(step) = step else { break };
                if matches!(step, ProjStep::Downcast(_)) {
                    places.insert((place.local, prefix.clone()));
                }
                prefix.push(step);
            }
        }
        for place in &collector.discriminants {
            let prefix: Option<Vec<ProjStep>> = steps(place).into_iter().collect();
            if let Some(prefix) = prefix {
                places.insert((place.local, prefix));
            }
        }
        places
    }

    pub fn new(
        ctx: &'ctx mut analyze::Analyzer<'tcx>,
        analysis_key: analyze::AnalysisKey<'tcx>,
        basic_block: BasicBlock,
    ) -> Self {
        let local_def_id = analysis_key.local_def_id;
        let owner_fn_id = analysis_key.owner_fn_id;
        let tcx = ctx.tcx;
        let drop_points = DropPoints::default();
        let body = Cow::Borrowed(tcx.optimized_mir(local_def_id.to_def_id()));
        let env = ctx.new_env();
        let local_decls = body.local_decls.clone();
        let prophecy_vars = Default::default();
        let type_builder = ctx.type_builder(ctx.def_ids(), owner_fn_id);
        let typing_env = analysis_key.typing_env(tcx);
        Self {
            ctx,
            tcx,
            local_def_id,
            in_proof: analyze::lemma::is_proof(tcx, local_def_id.to_def_id()),
            analysis_key,
            drop_points,
            window_reads: Default::default(),
            basic_block,
            body,
            type_builder,
            env,
            local_decls,
            prophecy_vars,
            typing_env,
        }
    }

    pub fn drop_points(&mut self, drop_points: DropPoints) -> &mut Self {
        self.drop_points = drop_points;
        self
    }

    pub fn window_reads(
        &mut self,
        window_reads: analyze::two_phase_borrow::WindowReads<'tcx>,
    ) -> &mut Self {
        self.window_reads = window_reads;
        self
    }

    pub fn values_of_run(&mut self, values: Rc<rty::ValuesOfRun<Local>>) -> &mut Self {
        self.env.set_values_of_run(values);
        self
    }

    pub fn body(&mut self, body: Body<'tcx>) -> &mut Self {
        self.local_decls = body.local_decls.clone();
        self.body = Cow::Owned(body);
        self
    }

    pub fn run(&mut self, expected: &BasicBlockType, expected_fn: &rty::FunctionType) {
        let span = tracing::info_span!(
            "bb",
            bb = ?self.basic_block,
            bb_index = self.basic_block.as_u32()
        );
        let _guard = span.enter();
        let site = analyze::TemplateSite::Code(self.local_def_id, self.basic_block);
        let previous = self.ctx.enter_template_site(site);
        self.register_enum_defs();
        let places = self.enum_places_to_expand();
        self.env.set_enum_places_to_expand(places);
        let resolutions = param_resolutions(self.ctx, &self.type_builder, &self.local_decls);
        self.env.set_param_resolutions(resolutions);

        let outer_fn_param_vars = self.bind_locals(&expected.as_ref().params);
        self.alloc_prophecies();
        self.analyze_statements();

        let location = self.body.terminator_loc(self.basic_block);
        let written = self.body.basic_blocks[self.basic_block]
            .terminator()
            .clone();
        self.check_variants_in_proof(|downcasts| downcasts.visit_terminator(&written, location));
        let term = self.elaborated_terminator();
        self.analyze_terminator_binds(&term, expected_fn, &outer_fn_param_vars);
        self.analyze_terminator_goto(&term, expected_fn, &outer_fn_param_vars);
        self.ctx.leave_template_site(previous);
    }
}

/// The types of the arguments of a call, one for each parameter of a callee of the ABI `abi`.
fn call_args(
    mut args: IndexVec<rty::FunctionParamIdx, rty::RefinedType<Var>>,
    abi: rty::FunctionAbi,
) -> IndexVec<rty::FunctionParamIdx, rty::RefinedType<Var>> {
    match abi {
        rty::FunctionAbi::Rust => {
            if args.is_empty() {
                // elaboration: we need at least one predicate variable in parameter (see mir_function_ty_impl)
                args.push(rty::RefinedType::unrefined(rty::Type::unit()).vacuous());
            }
        }
        rty::FunctionAbi::RustCall => {
            // &Closure, { v: (own i32, own bool) | v = (<0>, <false>) }
            // =>
            // &Closure, { v: i32 | (<v>, _) = (<0>, <false>) }, { v: bool | (_, <v>) = (<0>, <false>) }

            let rty::RefinedType { ty, mut refinement } = args.pop().expect("rust-call last arg");
            let ty = ty.into_tuple().expect("rust-call last arg is tuple");
            let mut replacement_tuple = Vec::new(); // will be (<v>, _) or (_, <v>)
            for elem in &ty.elems {
                let existential = refinement.existentials.push(elem.ty.to_sort());
                replacement_tuple.push(chc::Term::var(rty::RefinedTypeVar::Existential(
                    existential,
                )));
            }

            for (i, elem) in ty.elems.into_iter().enumerate() {
                // all tuple elements are boxed during the translation to rty::Type
                let mut param_ty = elem.deref();
                param_ty
                    .refinement
                    .push_conj(refinement.clone().subst_value_var(|| {
                        let mut value_elems = replacement_tuple.clone();
                        value_elems[i] = chc::Term::var(rty::RefinedTypeVar::Value).boxed();
                        chc::Term::tuple(value_elems)
                    }));
                args.push(param_ty);
            }

            tracing::info!(
                expected = %crate::pretty::FunctionParams::new(&args).display(),
                "rust-call expanded",
            );
        }
    }
    args
}

/// The clauses that make arguments of `expected_args` acceptable to parameters of `got_args`,
/// one for one, each parameter's refinement under the earlier arguments' refinements, in the
/// environment `builder` holds.
pub(crate) fn relate_param_sub_types<T: chc::Var>(
    got_args: IndexVec<rty::FunctionParamIdx, rty::RefinedType<rty::FunctionParamIdx>>,
    expected_args: &IndexVec<rty::FunctionParamIdx, rty::RefinedType<T>>,
    builder: &mut chc::ClauseBuilder,
    enum_defs: Option<&dyn rty::EnumDefProvider>,
) -> Vec<chc::Clause> {
    assert!(got_args.len() == expected_args.len());
    let singleton_params = singleton_params(&got_args);
    let got_args: IndexVec<rty::FunctionParamIdx, _> = got_args
        .into_iter()
        .map(|rty| subst_singleton_params(rty, &singleton_params))
        .collect();
    // TODO: check stys are equal
    for (param_idx, param_rty) in got_args.iter_enumerated() {
        let param_sort = param_rty.ty.to_sort();
        if !param_sort.is_singleton() {
            let chc_var = builder.add_mapped_var(param_idx, param_sort.clone());
            builder.add_environment_origin(
                debug::origin::Entry::parameter(param_idx, &param_sort)
                    .var_mapping(param_idx, chc_var),
            );
        }
    }
    let mut clauses = Vec::new();
    for ((param_idx, got_ty), expected_ty) in got_args.iter_enumerated().zip(expected_args) {
        let scope = rty::ScopedBuilder {
            builder: builder.clone(),
            enum_defs,
        };
        clauses.extend(scope.relate_sub_refined_type(expected_ty, got_ty));
        if singleton_params.contains_key(&param_idx) {
            builder
                .with_value_var(&got_ty.ty)
                .add_body(expected_ty.formula_with(enum_defs));
        } else {
            builder
                .with_mapped_value_var(param_idx)
                .add_body(expected_ty.formula_with(enum_defs));
        }
    }
    clauses
}

/// `facts` with the terms `lengths` in place of the variables of unknown array lengths.
fn with_lengths<FV: chc::Var>(
    mut facts: rty::Refinement<FV>,
    lengths: &LengthTerms<FV>,
) -> rty::Refinement<FV> {
    if !lengths.is_empty() {
        facts.body = facts.body.into_formula().subst_quantified(lengths).into();
    }
    facts
}

/// The checks that the parts of a ghost term give its value the facts `facts` of the type `value_ty`
/// ([`rty::FactsAtInstance::term_checks`]), its arguments of the types `arg_tys`; `None` where they do
/// not.
fn ghost_term_checks(
    facts: &rty::FactsAtInstance,
    formula_fn: &FormulaFn,
    value_ty: &rty::Type<rty::Closed>,
    arg_tys: &[Option<rty::Type<rty::Closed>>],
) -> Option<rty::Refinement<rty::FunctionParamIdx>> {
    // The value is the first parameter of the formula function.
    let param_tys: Vec<_> = std::iter::once(None)
        .chain(arg_tys.iter().cloned())
        .collect();
    let checks = facts.term_checks(formula_fn.ghost_term()?, value_ty, &param_tys)?;
    let checks = checks.map_var(|param| {
        rty::RefinedTypeVar::Free(rty::FunctionParamIdx::from(param.as_usize() - 1))
    });
    Some(checks.into())
}

/// The parameters of a singleton sort (such as `()`). They get no clause variable, so a
/// refinement that refers to one takes the sort's only value instead.
fn singleton_params(
    params: &IndexVec<rty::FunctionParamIdx, rty::RefinedType<rty::FunctionParamIdx>>,
) -> HashMap<rty::FunctionParamIdx, chc::Sort> {
    params
        .iter_enumerated()
        .map(|(idx, rty)| (idx, rty.ty.to_sort()))
        .filter(|(_, sort)| sort.is_singleton())
        .collect()
}

fn subst_singleton_params(
    rty: rty::RefinedType<rty::FunctionParamIdx>,
    singletons: &HashMap<rty::FunctionParamIdx, chc::Sort>,
) -> rty::RefinedType<rty::FunctionParamIdx> {
    rty.subst_var(|v| match singletons.get(&v) {
        Some(sort) => chc::Term::default_for(sort),
        None => chc::Term::var(v),
    })
}

/// Whether `THRUST_CALL_RESULT_DIRECT=1` asks for a call's result to be typed by the callee's
/// return type ([`Analyzer::type_call_direct`]) rather than by a template over the environment.
fn call_result_direct() -> bool {
    matches!(
        std::env::var("THRUST_CALL_RESULT_DIRECT").as_deref(),
        Ok("1")
    )
}

/// Whether a part of the contract `fn_ty` is left to the solver: a predicate variable in a
/// parameter's or the result's refinement, or an existential in the result's, which
/// [`rty::FunctionType::postcondition_formula`] does not state.
fn fn_ty_infers_part(fn_ty: &rty::FunctionType) -> bool {
    rty::Type::<rty::Closed>::Function(fn_ty.clone()).has_pred_var()
        || !fn_ty.ret.refinement.existentials.is_empty()
}
