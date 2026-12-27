//! Analysis of Rust MIR to generate a CHC system.
//!
//! The [`Analyzer`] generates subtyping constraints in the form of CHCs ([`chc::System`]).
//! The entry point is [`crate_::Analyzer::run`], followed by [`local_def::Analyzer::run`]
//! and [`basic_block::Analyzer::run`], while accumulating the necessary information in
//! [`Analyzer`]. Once [`chc::System`] is collected for the entire input, it invokes an external
//! CHC solver with the [`Analyzer::solve`] and subsequently reports the result.

use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::hash::Hash;
use std::rc::Rc;

use rustc_hir::lang_items::LangItem;
use rustc_index::IndexVec;
use rustc_middle::mir::{self, BasicBlock, Local};
use rustc_middle::ty::{self as mir_ty, TyCtxt};
use rustc_span::def_id::{DefId, LocalDefId};
use rustc_span::Symbol;

use crate::analyze;
use crate::chc::{self, ForallSortIdx};
use crate::pretty::PrettyDisplayExt as _;
use crate::refine::{self, ArrayLengthTypes, BasicBlockType, LengthVars, TypeBuilder};
use crate::rty;

pub(crate) mod annot;
mod annot_fn;
mod basic_block;
mod block_contract;
mod closure_hist_inv;
mod crate_;
mod derive;
pub(crate) mod derived_pred;
mod did_cache;
mod extern_spec;
mod field_models;
mod fn_mut_reuse;
mod ghost_const;
mod ghost_final_value;
mod invariant_args;
pub(crate) mod lemma;
mod local_def;
mod mem_drop;
mod model_at_instance;
mod model_eq;
mod mutex;
mod pred_inst;
pub(crate) use pred_inst::assoc_ty_in_impl;
mod reconstruct_box_new;
mod reconstruct_slice_indexing;
pub(crate) mod selection;
mod two_phase_borrow;
pub mod unanalyzed_entry;

// TODO: organize structure and remove cross dependency between refine
pub(crate) use basic_block::needs_own_precondition;
pub use did_cache::DefIdCache;

// Also the paths siblings use: analyze::{predicate_typing_env, trait_bounds, trait_item_args,
// fn_mut_bounded_params}.
use closure_hist_inv::HistInvRelations;
use extern_spec::{predicate_typing_env, trait_bounds, trait_item_args, SpecAssumptions};
use fn_mut_reuse::{fn_mut_bounded_params, has_fn_mut_closure, FnMutReuse};
use mutex::MutexInvariants;

fn scalar_const_term<T>(
    ty: mir_ty::Ty<'_>,
    val: &mir::ConstValue,
) -> Option<(rty::Type<T>, chc::Term<T>)> {
    use mir::interpret::Scalar;
    match (ty.kind(), val) {
        (mir_ty::TyKind::Int(_), mir::ConstValue::Scalar(Scalar::Int(v))) => Some((
            rty::Type::int_of_width(v.size().bits() as u32),
            chc::Term::int(v.to_int(v.size())),
        )),
        (mir_ty::TyKind::Uint(_), mir::ConstValue::Scalar(Scalar::Int(v))) => Some((
            rty::Type::uint_of_width(v.size().bits() as u32),
            chc::Term::int(v.to_uint(v.size())),
        )),
        (mir_ty::TyKind::Char, mir::ConstValue::Scalar(Scalar::Int(v))) => {
            Some((rty::Type::char(), chc::Term::int(v.to_uint(v.size()))))
        }
        (mir_ty::TyKind::Bool, mir::ConstValue::Scalar(Scalar::Int(v))) => {
            Some((rty::Type::bool(), chc::Term::bool(v.try_to_bool().unwrap())))
        }
        _ => None,
    }
}

fn fn_operand<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    args: mir_ty::GenericArgsRef<'tcx>,
    span: rustc_span::Span,
) -> mir::Operand<'tcx> {
    mir::Operand::Constant(Box::new(mir::ConstOperand {
        span,
        user_ty: None,
        const_: mir::Const::Val(
            mir::ConstValue::ZeroSized,
            mir_ty::Ty::new_fn_def(tcx, def_id, args),
        ),
    }))
}

/// The statements of a body that may carry a contract marker: those of its block, and those of
/// the labelled block its block ends with, where the clauses of a `closure!` contract that
/// leaves the closure's types to inference sit (`thrust-macros/src/closure.rs`,
/// `append_dead_clauses`).
pub fn contract_stmts<'tcx>(
    body: &'tcx rustc_hir::Expr<'tcx>,
) -> impl Iterator<Item = &'tcx rustc_hir::Stmt<'tcx>> {
    let rustc_hir::ExprKind::Block(block, _) = body.kind else {
        return [].iter().chain([].iter());
    };
    let labelled = match block.expr.map(|tail| tail.kind) {
        Some(rustc_hir::ExprKind::Block(inner, Some(_))) => inner.stmts,
        _ => &[],
    };
    block.stmts.iter().chain(labelled.iter())
}

/// The clause closure of a `closure!` contract that leaves the closure's types to inference:
/// the last argument of the helper call the marked statement is
/// (`thrust-macros/src/closure.rs`, `inferred_clauses`).
pub fn inferred_clause_closure<'tcx>(
    expr: &'tcx rustc_hir::Expr<'tcx>,
) -> Option<&'tcx rustc_hir::Expr<'tcx>> {
    let rustc_hir::ExprKind::Call(_, [.., clause]) = expr.kind else {
        return None;
    };
    matches!(clause.kind, rustc_hir::ExprKind::Closure(_)).then_some(clause)
}

/// The MIR of `local_def_id`, with the body of a formula closure (the clause of a `closure!`
/// contract that leaves the closure's types to inference) replaced by `unreachable`. Such a
/// closure is read from its HIR ([`annot_fn`]) and never runs, but rustc borrow checks it together
/// with the function it is written in, where a formula function's own borrow check is skipped
/// ([`mir_borrowck_skip_formula_fn`]). Creusot empties its specification closures the same way
/// (`creusot/src/cleanup_spec_closures.rs`).
pub fn mir_built_erase_formula_closure(
    tcx: rustc_middle::ty::TyCtxt<'_>,
    local_def_id: LocalDefId,
) -> &rustc_data_structures::steal::Steal<mir::Body<'_>> {
    let built = (rustc_interface::DEFAULT_QUERY_PROVIDERS.queries.mir_built)(tcx, local_def_id);
    let def_id = local_def_id.to_def_id();
    if !tcx.is_closure_like(def_id)
        || !analyze::annot::has_thrust_attr(tcx, def_id, &analyze::annot::formula_fn_path())
    {
        return built;
    }
    let mut body = built.steal();
    let unreachable = mir::Terminator {
        source_info: mir::SourceInfo::outermost(body.span),
        kind: mir::TerminatorKind::Unreachable,
    };
    let mut blocks = rustc_index::IndexVec::new();
    blocks.push(mir::BasicBlockData::new(Some(unreachable), false));
    *body.basic_blocks_mut() = blocks;
    tcx.alloc_steal_mir(body)
}

pub fn mir_borrowck_skip_formula_fn(
    tcx: rustc_middle::ty::TyCtxt<'_>,
    local_def_id: rustc_span::def_id::LocalDefId,
) -> rustc_middle::query::queries::mir_borrowck::ProvidedValue<'_> {
    // TODO: unify impl with local_def::Analyzer
    // if the def is closure defined in formula_fn
    let root_def_id = tcx.typeck_root_def_id(local_def_id.to_def_id());
    let is_annotated_as_formula_fn =
        analyze::annot::has_thrust_attr(
            tcx,
            local_def_id.to_def_id(),
            &analyze::annot::formula_fn_path(),
        ) || analyze::annot::has_thrust_attr(tcx, root_def_id, &analyze::annot::formula_fn_path());

    if is_annotated_as_formula_fn {
        tracing::debug!(?local_def_id, "skipping borrow check for formula fn");
        let dummy_result = rustc_middle::mir::ConcreteOpaqueTypes(Default::default());
        return Ok(tcx.arena.alloc(dummy_result));
    }

    analyze::block_contract::check_blocks_stay_in_host(tcx, local_def_id);
    analyze::block_contract::check_closure_parameters(tcx, local_def_id);
    analyze::block_contract::check_mut_ref_parameters(tcx, local_def_id);
    analyze::ghost_final_value::borrowed_variable::check(tcx, local_def_id);
    (rustc_interface::DEFAULT_QUERY_PROVIDERS
        .queries
        .mir_borrowck)(tcx, local_def_id)
}

pub fn local_of_function_param(idx: rty::FunctionParamIdx) -> Local {
    Local::from(idx.index() + 1)
}

pub fn function_param_of_local(local: Local) -> rty::FunctionParamIdx {
    rty::FunctionParamIdx::from(local.as_usize() - 1)
}

pub struct ReplacePlacesVisitor<'tcx> {
    replacements: HashMap<(Local, &'tcx [mir::PlaceElem<'tcx>]), mir::Place<'tcx>>,
    tcx: TyCtxt<'tcx>,
}

impl<'tcx> mir::visit::MutVisitor<'tcx> for ReplacePlacesVisitor<'tcx> {
    fn tcx(&self) -> TyCtxt<'tcx> {
        self.tcx
    }

    fn visit_place(
        &mut self,
        place: &mut mir::Place<'tcx>,
        _: mir::visit::PlaceContext,
        _: mir::Location,
    ) {
        let proj = place.projection.as_slice();
        for i in 0..=proj.len() {
            if let Some(to) = self.replacements.get(&(place.local, &proj[0..i])) {
                place.local = to.local;
                place.projection = self.tcx.mk_place_elems_from_iter(
                    to.projection.iter().chain(proj.iter().skip(i).cloned()),
                );
                return;
            }
        }
    }
}

impl<'tcx> ReplacePlacesVisitor<'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>) -> Self {
        Self {
            tcx,
            replacements: Default::default(),
        }
    }

    pub fn with_replacement(
        tcx: TyCtxt<'tcx>,
        from: mir::Place<'tcx>,
        to: mir::Place<'tcx>,
    ) -> Self {
        let mut visitor = Self::new(tcx);
        visitor.add_replacement(from, to);
        visitor
    }

    pub fn add_replacement(&mut self, from: mir::Place<'tcx>, to: mir::Place<'tcx>) {
        self.replacements
            .insert((from.local, from.projection.as_slice()), to);
    }

    pub fn visit_statement(&mut self, stmt: &mut mir::Statement<'tcx>) {
        // dummy location
        mir::visit::MutVisitor::visit_statement(self, stmt, mir::Location::START);
    }

    pub fn visit_terminator(&mut self, term: &mut mir::Terminator<'tcx>) {
        // dummy location
        mir::visit::MutVisitor::visit_terminator(self, term, mir::Location::START);
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DeferredDefMode {
    Analyze,
    NoAnalyze,
}

impl DeferredDefMode {
    fn should_analyze(&self) -> bool {
        matches!(self, DeferredDefMode::Analyze)
    }
}

/// How a use of a def reads its type ([`Analyzer::def_ty_with_args`] and its variants).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DefUse {
    /// Its contract only, without analyzing its body: a law whose proof the caller analyzes.
    Contract,
    /// A call or a function value: the body that runs, except for a trait method, whose
    /// trait-level contract a call reads while an impl's body runs.
    Call,
    /// A call that runs the def's own body, a trait method's default body included.
    Run,
}

impl DefUse {
    fn runs_body(self, tcx: TyCtxt<'_>, def_id: DefId) -> bool {
        match self {
            DefUse::Contract => false,
            DefUse::Call => tcx.trait_of_assoc(def_id).is_none(),
            DefUse::Run => true,
        }
    }
}

#[derive(Debug, Clone)]
struct DeferredDefTy<'tcx> {
    // the def that provides the spec (`expected_ty`). this is different from a key in defs when
    // the def is an extern_spec_fn (then it is the extern_spec_fn wrapper carrying the contract).
    local_def_id: LocalDefId,
    cache: Rc<RefCell<HashMap<InstantiationKey<'tcx>, rty::RefinedType>>>,
    mode: DeferredDefMode,
    // The target's generic arguments at the spec's own tail call (`None` when this def is
    // registered under its own def_id, not as an extern spec). The def_id key this is stored
    // under can be one shared blanket impl covering many instantiations of one of its type
    // parameters (`Vec<T, A>: Index<I>` for any `I: SliceIndex<[T]>` is one `index` def_id for
    // every `I`), while a spec written against it fixes that parameter to one concrete type
    // (`_extern_spec_vec_index` only ever calls it at `I = usize`). `def_ty_with_args` uses this
    // to refuse the spec's contract at a call whose actual `I` is not that one, rather than
    // handing every instantiation the `usize` one's contract.
    target_args: Option<mir_ty::GenericArgsRef<'tcx>>,
}

/// The `drop` method of `ty`'s `Drop` impl, when `ty` is an ADT whose impl is in the crate.
pub fn local_destructor(tcx: TyCtxt<'_>, ty: mir_ty::Ty<'_>) -> Option<DefId> {
    let adt = ty.ty_adt_def()?;
    let dtor = tcx.adt_destructor(adt.did())?;
    dtor.did.is_local().then_some(dtor.did)
}

/// Whether dropping a value of `ty` may run a destructor of the crate.
pub fn drop_runs_local_destructor<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: mir_ty::TypingEnv<'tcx>,
    ty: mir_ty::Ty<'tcx>,
) -> bool {
    reaches(tcx, typing_env, ty, |ty| {
        if local_destructor(tcx, ty).is_some() {
            return Reach::Found;
        }
        if ty.needs_drop(tcx, typing_env) {
            Reach::Parts
        } else {
            Reach::Stop
        }
    })
}

/// Whether dropping the parts of a value of `ty`, which its drop glue drops after its own
/// destructor, may run a destructor of the crate.
pub fn drop_of_parts_runs_local_destructor<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: mir_ty::TypingEnv<'tcx>,
    ty: mir_ty::Ty<'tcx>,
) -> bool {
    ty.needs_drop(tcx, typing_env)
        && held_tys(tcx, typing_env, ty)
            .into_iter()
            .any(|part| drop_runs_local_destructor(tcx, typing_env, part))
}

/// Whether a value of `ty` may hold a `&mut`, whose prophecy its drop would resolve.
pub fn may_hold_mut_ref<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: mir_ty::TypingEnv<'tcx>,
    ty: mir_ty::Ty<'tcx>,
) -> bool {
    reaches(tcx, typing_env, ty, |ty| match ty.kind() {
        mir_ty::TyKind::Ref(_, _, m) if m.is_mut() => Reach::Found,
        mir_ty::TyKind::Ref(..) | mir_ty::TyKind::RawPtr(..) => Reach::Stop,
        _ => Reach::Parts,
    })
}

/// The function that a call of `def_id` at `args` runs at every instance of the type parameters
/// `typing_env` is of. `None` when the instance chooses it, as for a method of a type parameter,
/// or the value does, as for one of a trait object.
pub fn resolved_callee<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: mir_ty::TypingEnv<'tcx>,
    def_id: DefId,
    args: mir_ty::GenericArgsRef<'tcx>,
) -> Option<mir_ty::Instance<'tcx>> {
    let resolved = mir_ty::Instance::try_resolve(tcx, typing_env, def_id, args);
    let resolved = resolved.ok().flatten();
    resolved.filter(|resolved| !matches!(resolved.def, mir_ty::InstanceKind::Virtual(..)))
}

/// What [`reaches`] does at a type.
pub enum Reach<'tcx> {
    Found,
    /// Looks at the types it holds.
    Parts,
    /// Looks at the types it holds and at this one, its model.
    PartsAndModel(mir_ty::Ty<'tcx>),
    Stop,
}

/// The number of types [`reaches`] looks at before it gives up and answers yes, which every caller
/// takes as the cautious answer. A polymorphically recursive type
/// (`struct N<T>(Option<Box<N<(T, T)>>>)`) holds unboundedly many.
pub const MAX_REACHED_TYS: usize = 1024;

/// The longest chain of nested instances of one `FnMut`-bounded def, each at a strictly deeper
/// type than the one it was reached from, that is analyzed before the recursion counts as
/// polymorphic. It is small because each nested instance analyzes the body again, so memory grows
/// fast; rustc's own recursion limit is far too large for that.
const MAX_GROWING_FN_MUT_INSTANCES: usize = 3;

/// Whether `visit` finds a type among `ty` and the types it holds ([`held_tys`]), looking into the
/// parts of a type where it says so. An associated type that rustc cannot normalize may stand for
/// any type, so the answer is yes there too. One that is known only to be the associated type of a
/// type parameter holds nothing here, as the parameter itself: the logic has both as opaque sorts.
pub fn reaches<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: mir_ty::TypingEnv<'tcx>,
    ty: mir_ty::Ty<'tcx>,
    mut visit: impl FnMut(mir_ty::Ty<'tcx>) -> Reach<'tcx>,
) -> bool {
    let mut visited = HashSet::new();
    let mut pending = vec![ty];
    while let Some(ty) = pending.pop() {
        if !visited.insert(ty) {
            continue;
        }
        if visited.len() > MAX_REACHED_TYS || !is_normalizable(tcx, typing_env, ty) {
            return true;
        }
        match visit(ty) {
            Reach::Found => return true,
            Reach::Parts => pending.extend(held_tys(tcx, typing_env, ty)),
            Reach::PartsAndModel(model) => {
                pending.extend(held_tys(tcx, typing_env, ty));
                pending.push(model);
            }
            Reach::Stop => {}
        }
    }
    false
}

fn is_normalizable<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: mir_ty::TypingEnv<'tcx>,
    ty: mir_ty::Ty<'tcx>,
) -> bool {
    !matches!(ty.kind(), mir_ty::TyKind::Alias(..))
        || tcx.try_normalize_erasing_regions(typing_env, ty).is_ok()
}

/// The types of the values a value of `ty` holds or refers to: the fields of every variant of an
/// ADT and its type arguments, the components of a tuple, an array or a closure, and the pointee
/// of a reference or a pointer. Field types are normalized, so an associated type names the type
/// it stands for. The parameters and the result of a function pointer are no values it holds.
pub fn held_tys<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: mir_ty::TypingEnv<'tcx>,
    ty: mir_ty::Ty<'tcx>,
) -> Vec<mir_ty::Ty<'tcx>> {
    match ty.kind() {
        mir_ty::TyKind::Adt(adt, args) => {
            let mut tys = adt_field_tys(tcx, typing_env, *adt, args);
            tys.extend(args.types());
            tys
        }
        mir_ty::TyKind::Tuple(tys) => tys.to_vec(),
        mir_ty::TyKind::Array(elem, _) | mir_ty::TyKind::Slice(elem) => vec![*elem],
        mir_ty::TyKind::Closure(_, args) => args.as_closure().upvar_tys().to_vec(),
        mir_ty::TyKind::Ref(_, pointee, _) | mir_ty::TyKind::RawPtr(pointee, _) => vec![*pointee],
        mir_ty::TyKind::Pat(base, _) => vec![*base],
        mir_ty::TyKind::Bool
        | mir_ty::TyKind::Char
        | mir_ty::TyKind::Int(_)
        | mir_ty::TyKind::Uint(_)
        | mir_ty::TyKind::Float(_)
        | mir_ty::TyKind::Str
        | mir_ty::TyKind::Never
        | mir_ty::TyKind::FnDef(..)
        | mir_ty::TyKind::FnPtr(..) => Vec::new(),
        // What these stand for is not known here; a caller that must not miss it asks for them.
        mir_ty::TyKind::Param(_) | mir_ty::TyKind::Alias(..) | mir_ty::TyKind::Dynamic(..) => {
            Vec::new()
        }
        // The logic has no value of these (`TypeBuilder::build`).
        mir_ty::TyKind::Foreign(_)
        | mir_ty::TyKind::UnsafeBinder(_)
        | mir_ty::TyKind::CoroutineClosure(..)
        | mir_ty::TyKind::Coroutine(..)
        | mir_ty::TyKind::CoroutineWitness(..)
        | mir_ty::TyKind::Bound(..)
        | mir_ty::TyKind::Placeholder(_)
        | mir_ty::TyKind::Infer(_)
        | mir_ty::TyKind::Error(_) => Vec::new(),
    }
}

/// The types of the fields of every variant of `adt` at `args`, normalized.
pub fn adt_field_tys<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: mir_ty::TypingEnv<'tcx>,
    adt: mir_ty::AdtDef<'tcx>,
    args: mir_ty::GenericArgsRef<'tcx>,
) -> Vec<mir_ty::Ty<'tcx>> {
    adt.all_fields()
        .map(|field| normalize(tcx, typing_env, field.ty(tcx, args)))
        .collect()
}

/// The types of the fields of a tuple or a struct, normalized.
pub fn field_tys<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: mir_ty::TypingEnv<'tcx>,
    ty: mir_ty::Ty<'tcx>,
) -> Option<Vec<mir_ty::Ty<'tcx>>> {
    match ty.kind() {
        mir_ty::TyKind::Tuple(tys) => Some(tys.to_vec()),
        mir_ty::TyKind::Adt(adt, args) if adt.is_struct() => {
            Some(adt_field_tys(tcx, typing_env, *adt, args))
        }
        _ => None,
    }
}

/// `value` with its regions erased and its types normalized, as
/// `TyCtxt::try_normalize_erasing_regions` does, except that a type rustc cannot normalize in
/// `typing_env` is left as it is instead of making the whole of `value` fail.
pub fn normalize<'tcx, T>(tcx: TyCtxt<'tcx>, typing_env: mir_ty::TypingEnv<'tcx>, value: T) -> T
where
    T: mir_ty::TypeFoldable<TyCtxt<'tcx>>,
{
    use mir_ty::TypeSuperFoldable as _;

    struct Normalize<'tcx> {
        tcx: TyCtxt<'tcx>,
        typing_env: mir_ty::TypingEnv<'tcx>,
    }
    impl<'tcx> mir_ty::TypeFolder<TyCtxt<'tcx>> for Normalize<'tcx> {
        fn cx(&self) -> TyCtxt<'tcx> {
            self.tcx
        }

        fn fold_ty(&mut self, ty: mir_ty::Ty<'tcx>) -> mir_ty::Ty<'tcx> {
            self.tcx
                .try_normalize_erasing_regions(self.typing_env, ty)
                .unwrap_or_else(|_| ty.super_fold_with(self))
        }

        fn fold_const(&mut self, ct: mir_ty::Const<'tcx>) -> mir_ty::Const<'tcx> {
            self.tcx
                .try_normalize_erasing_regions(self.typing_env, ct)
                .unwrap_or_else(|_| ct.super_fold_with(self))
        }
    }
    tcx.erase_regions(value)
        .fold_with(&mut Normalize { tcx, typing_env })
}

#[derive(Debug, Clone)]
struct GenericDefTy<'tcx> {
    // this is different from a key in defs when the def is extern_spec_fn
    local_def_id: LocalDefId,
    cache: Rc<RefCell<HashMap<InstantiationKey<'tcx>, rty::RefinedType>>>,
    rty: Option<rty::RefinedType>,
    // The target's generic arguments at the spec's own tail call, as in `DeferredDefTy` (`None`
    // when this def is registered under its own def_id).
    target_args: Option<mir_ty::GenericArgsRef<'tcx>>,
    // Whether the target takes ghost const arguments, which its spec's tail call may fix or
    // repeat (see `extern_spec::bind_spec_args_of_target`).
    target_takes_ghost_consts: bool,
}

impl<'tcx> GenericDefTy<'tcx> {
    /// The arguments its spec is read at for a call of the target at `call_args`: the spec's own
    /// parameters bound by its tail call, so that a parameter is found by the target parameter
    /// it is passed as, not by its position (a lifetime of the target's impl is no generic of a
    /// free-function spec when only its parameter types name it). A def registered under its
    /// own def_id is read at `call_args`. A spec is registered as the generic def only when its
    /// tail call binds at the target's own parameters (`is_narrower_local_spec`), so a call it
    /// does not bind is a defect, not a call to read positionally.
    fn spec_args(
        &self,
        tcx: TyCtxt<'tcx>,
        call_args: mir_ty::GenericArgsRef<'tcx>,
    ) -> mir_ty::GenericArgsRef<'tcx> {
        let Some(target_args) = self.target_args else {
            return call_args;
        };
        extern_spec::bind_spec_args_of_target(
            tcx,
            self.local_def_id,
            target_args,
            call_args,
            self.target_takes_ghost_consts,
        )
        .unwrap_or_else(|| {
            tcx.dcx().span_fatal(
                tcx.def_span(self.local_def_id),
                "the extern spec's tail call does not bind the target's parameters",
            )
        })
    }
}

// TODO: key this on the callee and its arguments alone, once analyzing a body no longer
// depends on who is calling.
//
// `caller_def_id` is here because the body of a generic def is re-analyzed under the
// caller's `owner_fn_id`, and that owner is what interprets a `ParamTy`'s index: without
// it, `TypeBuilder::param_def_id` resolves index 0 of one def and index 0 of another to
// the same declaration site. It also selects the `TypingEnv` normalization runs in and
// mints the closure pre/post forall-pred identities. So a body is analyzed once per
// (type arguments, calling function) rather than once per monomorphization, which is
// superlinear in call sites -- the shape that a small generic function called from many
// places runs into. Giving the body analysis the callee as its owner would make it
// caller-independent and let this be a monomorphization cache.
#[derive(Debug, Clone, Copy, Hash, PartialEq, Eq)]
struct InstantiationKey<'tcx> {
    generic_args: mir_ty::GenericArgsRef<'tcx>,
    caller_def_id: DefId,
    /// For a formula function translated as a contract, the function whose ghost const arguments
    /// it binds ([`ghost_const`]); `None` otherwise.
    contract_of: Option<DefId>,
}

/// A type that the analysis has of a function at the type arguments `args`, for the calls that the
/// body of `analyzed_for` makes.
pub struct AnalyzedFnTy<'tcx> {
    pub args: mir_ty::GenericArgsRef<'tcx>,
    pub analyzed_for: DefId,
    pub ty: rty::FunctionType,
}

/// Identifies one instance of a predicate with a Rust body: the predicate, its generic
/// arguments, and the calling function when those arguments mention its type parameters.
type PredicateInstanceKey<'tcx> = (DefId, mir_ty::GenericArgsRef<'tcx>, Option<DefId>);

/// Whether the generic arguments `new` of a definition grow from its arguments `old`: they differ,
/// and each type in `new` contains the type at the same position in `old`, while every other
/// argument is the same.
fn generic_args_grow_from<'tcx>(
    new: mir_ty::GenericArgsRef<'tcx>,
    old: mir_ty::GenericArgsRef<'tcx>,
) -> bool {
    new != old
        && new.len() == old.len()
        && new
            .iter()
            .zip(old.iter())
            .all(|(new_arg, old_arg)| match new_arg.kind() {
                mir_ty::GenericArgKind::Type(new_ty) => new_ty.walk().any(|arg| arg == old_arg),
                mir_ty::GenericArgKind::Lifetime(_) | mir_ty::GenericArgKind::Const(_) => {
                    new_arg == old_arg
                }
            })
}

/// The arguments `def_id`'s body is instantiated at, given those Thrust analyzes it at. Thrust
/// analyzes a closure at its parent's arguments, but its body may also name the parameters rustc
/// adds after the parent's (the kind, the signature and the upvars), as a promoted constant such
/// as a panic message does; they take the values of the closure's own type at the parent's
/// arguments.
pub fn body_args<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    args: mir_ty::GenericArgsRef<'tcx>,
) -> mir_ty::GenericArgsRef<'tcx> {
    if !tcx.is_closure_like(def_id) || args.len() != tcx.generics_of(def_id).parent_count {
        return args;
    }
    let own_args = match tcx.type_of(def_id).instantiate_identity().kind() {
        mir_ty::TyKind::Closure(_, own_args)
        | mir_ty::TyKind::CoroutineClosure(_, own_args)
        | mir_ty::TyKind::Coroutine(_, own_args) => *own_args,
        _ => return args,
    };
    mir_ty::EarlyBinder::bind(own_args).instantiate(tcx, args)
}

/// The environment that gives the types of the const parameters of `owner` and nothing else. rustc
/// needs them to select an impl over a const parameter (`impl<const N: usize> Model for S<N>`) and
/// panics in an empty environment.
pub fn const_param_typing_env<'tcx>(tcx: TyCtxt<'tcx>, owner: DefId) -> mir_ty::TypingEnv<'tcx> {
    let const_types = tcx
        .param_env(owner)
        .caller_bounds()
        .iter()
        .filter(|clause| {
            matches!(
                clause.kind().skip_binder(),
                mir_ty::ClauseKind::ConstArgHasType(..)
            )
        });
    mir_ty::TypingEnv {
        param_env: mir_ty::ParamEnv::new(tcx.mk_clauses_from_iter(const_types)),
        ..mir_ty::TypingEnv::fully_monomorphized()
    }
}

/// The error of a variable or a value of type `ty` whose arrays have lengths that are not known
/// ([`Analyzer::facts_ty`]).
pub fn array_lengths_error(ty: mir_ty::Ty<'_>) -> String {
    format!(
        "the lengths of the arrays in a value of type `{ty}` cannot be stated: its model has another \
         sort at an array than the array's model"
    )
}

/// The arguments of the law `law_def_id` at the arguments `trait_args` of its trait. The parameters a
/// law may have beside its trait's are lifetimes (`register_trait_laws`).
pub fn law_args<'tcx>(
    tcx: TyCtxt<'tcx>,
    law_def_id: DefId,
    trait_args: mir_ty::GenericArgsRef<'tcx>,
) -> mir_ty::GenericArgsRef<'tcx> {
    trait_args.extend_to(tcx, law_def_id, |_, _| tcx.lifetimes.re_erased.into())
}

/// The `Fn`, `FnMut` or `FnOnce` bound that `param_env` gives the type parameter `param`, and which
/// of the three it is: the most specific one when several bound it, the one its calls go through.
pub fn closure_param_bound<'tcx>(
    tcx: TyCtxt<'tcx>,
    param_env: mir_ty::ParamEnv<'tcx>,
    param: mir_ty::ParamTy,
) -> Option<(mir_ty::ClosureKind, mir_ty::PolyTraitPredicate<'tcx>)> {
    param_env
        .caller_bounds()
        .iter()
        .filter_map(|clause| clause.as_trait_clause())
        .filter(|pred| pred.skip_binder().self_ty() == param.to_ty(tcx))
        .filter_map(|pred| Some((tcx.fn_trait_kind_from_def_id(pred.def_id())?, pred)))
        .reduce(|first, other| {
            if first.0.extends(other.0) {
                first
            } else {
                other
            }
        })
}

/// The trait whose method the contract of the closure `callee_ty` describes, a closure or a closure
/// type parameter of `param_env`: a call through a less specific trait borrows the receiver into the
/// one that method takes. `None` at any other type.
pub fn closure_contract_kind<'tcx>(
    tcx: TyCtxt<'tcx>,
    param_env: mir_ty::ParamEnv<'tcx>,
    callee_ty: mir_ty::Ty<'tcx>,
) -> Option<mir_ty::ClosureKind> {
    match callee_ty.kind() {
        mir_ty::TyKind::Closure(_, args) => Some(args.as_closure().kind()),
        mir_ty::TyKind::Param(param) => {
            closure_param_bound(tcx, param_env, *param).map(|(kind, _)| kind)
        }
        _ => None,
    }
}

/// Whether Thrust injects its `std.rs` into the crate; with `THRUST_NO_INJECT_STD=1` the crate
/// includes `std.rs` as a source file instead, or does without it.
pub fn std_injected() -> bool {
    !matches!(std::env::var("THRUST_NO_INJECT_STD").as_deref(), Ok("1"))
}

/// Whether `def_id` comes from the injected `std.rs`.
pub fn is_injected_std(tcx: mir_ty::TyCtxt<'_>, def_id: LocalDefId) -> bool {
    let span = tcx.def_span(def_id);
    matches!(
        tcx.sess.source_map().span_to_filename(span),
        rustc_span::FileName::Custom(name) if name == crate::INJECTED_STD_FILE_NAME
    )
}

/// Whether `def_id` is marked `#[thrust::unreachable]`, an alias for `#[thrust::trusted]` with
/// `requires(false)` and `ensures(true)`.
pub fn is_annotated_as_unreachable(tcx: mir_ty::TyCtxt<'_>, def_id: DefId) -> bool {
    analyze::annot::has_thrust_attr(tcx, def_id, &annot::unreachable_path())
}

/// Whether `def_id` has the contract of `#[thrust::unreachable]`: marked so, or the `fmt` of a
/// derived `Debug`, which has no mark ([`derive::is_debug_fmt`]).
pub fn is_taken_as_unreachable(tcx: mir_ty::TyCtxt<'_>, def_id: DefId) -> bool {
    is_annotated_as_unreachable(tcx, def_id) || derive::is_debug_fmt(tcx, def_id)
}

/// Whether `def_id` is `#[thrust::trusted]`, also through `#[thrust::unreachable]`.
pub fn is_trusted(tcx: mir_ty::TyCtxt<'_>, def_id: DefId) -> bool {
    analyze::annot::has_thrust_attr(tcx, def_id, &annot::trusted_path())
        || is_taken_as_unreachable(tcx, def_id)
}

/// Whether `def_id` is a method of a trait impl.
pub fn is_trait_impl_method(tcx: mir_ty::TyCtxt<'_>, def_id: DefId) -> bool {
    tcx.def_kind(tcx.parent(def_id)) == (rustc_hir::def::DefKind::Impl { of_trait: true })
}

/// Whether `resolved`, the impl method a call of the trait method `def_id` resolves to, is from
/// a crate other than the one analyzed and `std`/`core`/`alloc`: nothing checks its body against
/// a trait-level spec of `std.rs`, which describes std's impls and the crate's own, so it takes
/// none.
pub fn is_unchecked_foreign_impl(tcx: mir_ty::TyCtxt<'_>, def_id: DefId, resolved: DefId) -> bool {
    resolved != def_id
        && !resolved.is_local()
        && !matches!(
            tcx.crate_name(resolved.krate).as_str(),
            "std" | "core" | "alloc"
        )
}

/// Identifies one analysis instance of a function body.
///
/// A def may be analyzed more than once: the placeholder analysis (with the
/// type parameters left as forall sorts) and, when a generic def is called at
/// concrete type arguments, one analysis per instantiation. Each instance owns
/// its own basic-block types so that nested analyses of the same def (e.g. a
/// recursive generic function) do not clobber each other.
#[derive(Debug, Clone, Copy, Hash, PartialEq, Eq)]
pub struct AnalysisKey<'tcx> {
    local_def_id: LocalDefId,
    generic_args: mir_ty::GenericArgsRef<'tcx>,
    owner_fn_id: DefId,
}

impl<'tcx> AnalysisKey<'tcx> {
    pub fn new(
        local_def_id: LocalDefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        owner_fn_id: DefId,
    ) -> Self {
        Self {
            local_def_id,
            generic_args,
            owner_fn_id,
        }
    }

    /// The typing environment for resolving associated types, layouts and instances in the
    /// analyzed body. The type parameters that the arguments mention are the owner's: a caller's
    /// where the body is analyzed at a call's arguments, the def's own where it is analyzed over
    /// them. So only the owner's where-clauses can resolve a projection over them. That the
    /// arguments are equal to the def's identity arguments does not tell the two apart, as a
    /// caller's parameter may have the name and the index of the def's.
    pub fn typing_env(&self, tcx: TyCtxt<'tcx>) -> mir_ty::TypingEnv<'tcx> {
        use mir_ty::TypeVisitableExt as _;
        let params_of = if self.generic_args.has_param() {
            self.owner_fn_id
        } else {
            self.local_def_id.to_def_id()
        };
        mir_ty::TypingEnv::post_analysis(tcx, params_of)
    }
}

#[derive(Debug, Clone)]
enum DefTy<'tcx> {
    /// The type of a function, and the def that carries its written contract: the function itself
    /// or its extern spec. `None` for the lang item `panic`, which has none.
    Concrete(rty::RefinedType, Option<LocalDefId>),
    Generic(GenericDefTy<'tcx>),
    // Several extern specs can share one target, each covering the instantiations its tail call
    // and bounds cover (see `bind_spec_args`), when no two of them can cover one instance
    // (`extern_spec::specs_overlap`); a call takes the one that covers it.
    Deferred(Vec<DeferredDefTy<'tcx>>),
}

#[derive(Debug, Clone)]
struct BasicBlockDef {
    ty: BasicBlockType,
    has_precondition: bool,
    has_param_types: bool,
}

/// The definitions of the enums the crate's types name: those whose datatypes the query declares
/// ([`Analyzer::get_or_register_enum_def`]) and, under `THRUST_CHECK_OVERFLOW`, every enum a type built
/// so far names, whose definition the facts of its payloads read
/// ([`refine::TypeBuilder::register_enum_def`]). Without the option the facts of a payload, those of
/// its `char`s, are read only of the enums registered ([`rty::EnumDefProvider::has_enum_def`]).
#[derive(Debug, Clone, Default)]
pub struct EnumDefs {
    defs: HashMap<DefId, rty::EnumDatatypeDef>,
    /// The enums whose datatypes the query declares.
    declared: HashSet<DefId>,
    /// The enums whose definitions are being built: a field of a recursive enum names it again.
    building: HashSet<DefId>,
}

impl EnumDefs {
    pub fn find_by_name(&self, name: &chc::DatatypeSymbol) -> Option<&rty::EnumDatatypeDef> {
        self.defs.values().find(|def| &def.name == name)
    }

    pub fn get(&self, def_id: DefId) -> Option<&rty::EnumDatatypeDef> {
        self.defs.get(&def_id)
    }

    pub fn insert(&mut self, def_id: DefId, def: rty::EnumDatatypeDef) {
        self.building.remove(&def_id);
        self.defs.insert(def_id, def);
    }

    /// Whether the definition of `def_id` is to be built now: it is neither registered nor being
    /// built. Marks it as being built.
    pub fn start_building(&mut self, def_id: DefId) -> bool {
        !self.defs.contains_key(&def_id) && self.building.insert(def_id)
    }

    /// Marks the datatype of `def_id` declared; whether it was not yet.
    pub fn declare(&mut self, def_id: DefId) -> bool {
        self.declared.insert(def_id)
    }
}

impl refine::EnumDefProvider for Rc<RefCell<EnumDefs>> {
    fn enum_def(&self, name: &chc::DatatypeSymbol) -> rty::EnumDatatypeDef {
        self.borrow().find_by_name(name).unwrap().clone()
    }

    fn has_enum_def(&self, name: &chc::DatatypeSymbol) -> bool {
        self.borrow().find_by_name(name).is_some()
    }
}

pub type Env = refine::Env<Rc<RefCell<EnumDefs>>>;
pub type TypeParamMap<'tcx> = HashMap<TypeParam, ForallSortIdx>;

#[derive(Eq, PartialEq, Hash, Debug, Clone)]
pub enum TypeParam {
    /// A type parameter identified by its declaration def_id and its
    /// **local** index within the declaring item (i.e. lifetime and const
    /// parameters are skipped). Using the local index lets monomorphization
    /// substitute it with the actual generic argument at the same position.
    GenericType { param_def_id: DefId, local_idx: u32 },
    /// A projection that does not normalize: the associated item, its arguments' types and their
    /// names ([`refine::TypeBuilder::generic_args_symbol`]), which tell apart arguments of one sort.
    AssocType(DefId, Vec<rty::Type<rty::Closed>>, String),
}

#[derive(Debug, Clone)]
struct DeferredFormulaFnDef<'tcx> {
    // Keyed on the owner as well as the type arguments: a lifted formula is translated
    // under the owner's `TypeBuilder`, which is what turns a `ParamTy` into a forall sort.
    // Two functions each declaring a first type parameter are indistinguishable by their
    // `GenericArgsRef` alone, so dropping the owner hands one function's translation --
    // its forall sorts, and the trait predicate instances named after them -- to the other.
    cache: Rc<RefCell<HashMap<InstantiationKey<'tcx>, annot_fn::FormulaFn<'tcx>>>>,
}

#[derive(Clone)]
pub struct Analyzer<'tcx> {
    tcx: TyCtxt<'tcx>,

    /// Collection of refined known def types.
    ///
    /// currently contains only local-def templates,
    /// but will be extended to contain externally known def's refinement types
    /// (at least for every defs referenced by local def bodies)
    defs: HashMap<DefId, DefTy<'tcx>>,

    /// Collection of functions with `#[thrust::formula_fn]` attribute.
    formula_fns: HashMap<LocalDefId, DeferredFormulaFnDef<'tcx>>,
    /// The variant of each lemma companion with one, collected once from the wrappers.
    lemma_variants: HashMap<DefId, (DefId, mir_ty::GenericArgsRef<'tcx>)>,
    /// Instances of predicates with a Rust body; see [`Analyzer::predicate_with_args`].
    predicate_instances: Rc<RefCell<HashMap<PredicateInstanceKey<'tcx>, chc::UserDefinedPred>>>,
    /// How many instances of each predicate [`Analyzer::predicate_with_args`] has made, which
    /// numbers the next one among that predicate's own.
    predicate_instance_counts: Rc<RefCell<HashMap<DefId, usize>>>,
    /// The predicate instances whose bodies are being translated, innermost last.
    defining_predicates: Rc<RefCell<Vec<PredicateInstanceKey<'tcx>>>>,
    /// The instances of `#[thrust::opaque]` predicates and logic functions, each with its item;
    /// see [`Analyzer::mark_opaque_predicates`].
    opaque_predicates: Rc<RefCell<Vec<(chc::UserDefinedPred, LocalDefId)>>>,
    /// The bodies being analyzed, innermost last, each with the number of clauses when its
    /// current stretch began; `None` for clauses that belong to no body
    /// ([`Analyzer::logic_fn_checks`]). See [`Analyzer::enter_body`].
    body_stack: Rc<RefCell<Vec<BodyStretch>>>,
    /// The clauses each analyzed body pushed, as stretches of clause indices.
    body_clauses: Rc<RefCell<Vec<BodyClauses>>>,
    /// The termination and body checks of each logic function, by the function; see
    /// [`Analyzer::logic_fn_checks`].
    logic_fn_check_clauses: Rc<RefCell<Vec<BodyClauses>>>,
    /// The result type of each logic function defined so far and the facts of its sequences'
    /// elements under their premise (`Analyzer::logic_fn_elem_law`), by its symbol: what a call of
    /// it in another definition's body is known to have (`checked_logic_fn_body`).
    logic_fn_results: Rc<RefCell<HashMap<chc::UserDefinedPred, LogicFnResult>>>,

    /// Resulting CHC system.
    system: Rc<RefCell<chc::System>>,

    /// In the order of the analysis: the report shows a generic function by its first instance.
    basic_blocks: rustc_data_structures::fx::FxIndexMap<
        AnalysisKey<'tcx>,
        HashMap<BasicBlock, BasicBlockDef>,
    >,
    def_ids: did_cache::DefIdCache<'tcx>,

    enum_defs: Rc<RefCell<EnumDefs>>,

    type_params: Rc<RefCell<TypeParamMap<'tcx>>>,

    /// The variables that stand for the lengths of arrays that are const parameters.
    length_vars: LengthVars<'tcx>,
    /// The ranges of the variables over type parameters that the formulas translated so far bind.
    type_ranges: rty::TypeRanges,

    /// Where each [`chc::ForallPred`] standing for a trait predicate came from,
    /// so that an instantiation of the item that quantified over it can say
    /// which impl's predicate it resolves to.
    forall_pred_origins: Rc<RefCell<HashMap<chc::ForallPred, pred_inst::ForallPredOrigin<'tcx>>>>,
    /// Predicate definitions an instantiation asked for and that
    /// [`Analyzer::emit_pending_pred_instances`] has yet to emit.
    pending_pred_instances: Rc<RefCell<Vec<pred_inst::PendingPredInstance<'tcx>>>>,
    /// The `#[thrust::law]` functions of each trait, keyed by the trait, in the order the traits'
    /// laws were registered (source order), so that the laws are checked in the same order on
    /// every run: the order decides the numbering of the unknowns and the order of the clauses,
    /// which the solver's time depends on (see `analyze_local_defs`).
    trait_laws: Rc<RefCell<rustc_data_structures::fx::FxIndexMap<DefId, Vec<DefId>>>>,
    /// Uses of a trait predicate through a type parameter whose laws
    /// [`Analyzer::emit_pending_laws`] has yet to state.
    pending_laws: Rc<RefCell<Vec<pred_inst::PendingLaw<'tcx>>>>,
    /// Defs whose body has been analyzed at fully concrete type arguments, as the callee of
    /// a call site; see [`Analyzer::has_concrete_instance`].
    concrete_instances: Rc<RefCell<HashSet<LocalDefId>>>,
    /// The generic defs whose bodies were analyzed at concrete arguments, and those arguments.
    analyzed_instances: RefCell<Vec<(DefId, mir_ty::GenericArgsRef<'tcx>)>>,
    /// See [`HistInvRelations`].
    hist_inv_relations: HistInvRelations<'tcx>,
    /// See [`MutexInvariants`].
    mutex_invariants: MutexInvariants<'tcx>,
    /// See [`FnMutReuse`].
    fn_mut_reuse: FnMutReuse,
    /// See [`SpecAssumptions`].
    spec_assumptions: SpecAssumptions<'tcx>,
    /// The instances `(def, generic args, caller)` that use a generic def's contract as
    /// instantiated; see [`Analyzer::check_reused_spec_bounds`].
    reused_generic_instances: RefCell<Vec<(DefId, mir_ty::GenericArgsRef<'tcx>, DefId)>>,
    /// See [`Analyzer::adts_with_model_of_some_instances`].
    adts_with_model_of_some_instances: std::cell::OnceCell<HashSet<DefId>>,
    /// The instances of `FnMut`-bounded defs whose bodies are being analyzed, innermost last.
    fn_mut_instances_in_analysis: RefCell<Vec<(DefId, mir_ty::GenericArgsRef<'tcx>)>>,
    /// See [`Analyzer::contract_written`].
    contract_written: RefCell<HashMap<LocalDefId, bool>>,
    /// The generic defs of a crate with an `Invariant` impl that are verified once over their
    /// type parameters for their written contract and analyzed at each instance as well.
    per_instance_too: HashSet<DefId>,
    /// The options of the passes the system goes through, read once when the analysis starts.
    pass_options: chc::passes::Options,
    /// The types of the functions each basic block calls, recorded only when the passes want
    /// the loop heads ([`chc::passes::Options::wants_loop_heads`]), whose contracts are handed
    /// over with a loop head.
    called_fn_tys: HashMap<(AnalysisKey<'tcx>, BasicBlock), Vec<rty::FunctionType>>,
    /// The loop heads handed to the passes ([`chc::passes::LoopHead`]).
    loop_heads: Vec<chc::passes::LoopHead>,
    /// The local methods of trait impls that carry a contract of their own, given by an
    /// extern-spec wrapper; see [`Analyzer::has_own_impl_contract`].
    impl_methods_with_own_contract: rustc_data_structures::fx::FxIndexSet<DefId>,
    /// Each derived predicate declared at an impl, by symbol; see [`derived_pred`].
    derived_preds: Rc<RefCell<HashMap<chc::UserDefinedPred, derived_pred::DerivedAt>>>,
    /// Each trait law checked for an impl that inherits it, as (impl, law).
    inherited_laws_checked: Rc<RefCell<HashSet<(DefId, DefId)>>>,
    /// The local generic impls whose laws are checked at each instance; see
    /// [`derived_pred::per_instance_law_impls`].
    pub(crate) per_instance_law_impls: HashSet<DefId>,
    /// Each trait law checked at the trait arguments of an instance of such an impl, as (law,
    /// trait arguments).
    instance_laws_checked: RefCell<HashSet<(DefId, mir_ty::GenericArgsRef<'tcx>)>>,
    /// Each use of a trait law's contract while there are such impls, as (law, arguments).
    law_uses: RefCell<Vec<(DefId, mir_ty::GenericArgsRef<'tcx>)>>,
    /// The template being made now, for the predicate variables allocated meanwhile.
    template_site: Option<TemplateSite>,
    /// The variable each argument of a template's predicate variable is, by the variable.
    template_vars: HashMap<chc::PredVarId, Vec<Option<chc::debug::ErasedVar>>>,
    /// Where each template's predicate variable was made.
    template_sites: HashMap<chc::PredVarId, TemplateSite>,
    /// Where the written contract of each function is annotated, for the report.
    contract_annotations: HashMap<DefId, ContractAnnotations>,
    /// Where the written invariant of each loop, by its header, is annotated, for the report.
    invariant_annotations: HashMap<(LocalDefId, BasicBlock), Vec<rustc_span::Span>>,
    /// Each `assume!` the analysis took, in the order it took them.
    assumptions: Vec<AssumeSite>,
    /// The fn-like defs whose bodies are trusted rather than analyzed.
    trusted_bodies: HashSet<LocalDefId>,
    /// The functions whose `pre!` each analyzed body's calls into code Thrust does not analyze
    /// state.
    stated_function_pres: Vec<unanalyzed_entry::StatedFunctionPre<'tcx>>,
    /// What the analysis did with the body of each function, for the report.
    body_checks: BodyChecks,
    /// The functions each body calls, for the report.
    called_fns: CalledFns,
}

/// An `assume!` the analysis took: where it is written, the body it is in, and its formula
/// function.
#[derive(Debug, Clone, Copy)]
pub struct AssumeSite {
    pub span: rustc_span::Span,
    pub owner: LocalDefId,
    pub formula: DefId,
}

/// What the analysis did with the body of each function, shared by the analyzers that decide it.
#[derive(Debug, Clone, Default)]
pub struct BodyChecks(Rc<RefCell<HashMap<LocalDefId, BodyCheck>>>);

impl BodyChecks {
    /// Keeps what the analysis did with the body of `def`. An analysis of the body overrides any
    /// earlier decision (a generic def left to its instances, then analyzed at one), and is
    /// overridden by none; otherwise the first decision is kept.
    pub fn record(&self, def: LocalDefId, check: BodyCheck) {
        let mut checks = self.0.borrow_mut();
        let kept = checks.entry(def).or_insert(check);
        if check == BodyCheck::Checked {
            *kept = check;
        }
    }

    pub fn get(&self, def: LocalDefId) -> Option<BodyCheck> {
        self.0.borrow().get(&def).copied()
    }

    pub fn snapshot(&self) -> HashMap<LocalDefId, BodyCheck> {
        self.0.borrow().clone()
    }
}

/// The functions each body calls, by the caller's own def (a closure's calls are its own).
/// A callee is the function the analysis resolves the call to, or, of a call through a type
/// parameter or one the caller's types leave open, the trait method called.
#[derive(Debug, Clone, Default)]
pub struct CalledFns(Rc<RefCell<HashMap<LocalDefId, HashSet<DefId>>>>);

impl CalledFns {
    pub fn record(&self, caller: LocalDefId, callee: DefId) {
        self.0
            .borrow_mut()
            .entry(caller)
            .or_default()
            .insert(callee);
    }

    pub fn snapshot(&self) -> HashMap<LocalDefId, HashSet<DefId>> {
        self.0.borrow().clone()
    }
}

/// What a reveal reveals: the opaque functions of `module` (a bare `#[thrust::reveal]`, and a
/// logic function's checks) and those `named` (`#[thrust::reveal(path, ..)]`); a function may carry
/// both forms.
#[derive(Debug, Clone, Default)]
struct RevealScope {
    module: Option<LocalDefId>,
    named: HashSet<LocalDefId>,
}

impl RevealScope {
    fn of_module(module: LocalDefId) -> Self {
        RevealScope {
            module: Some(module),
            named: HashSet::new(),
        }
    }

    fn contains(&self, def: LocalDefId, module_of_def: LocalDefId) -> bool {
        self.module == Some(module_of_def) || self.named.contains(&def)
    }
}

/// A stretch of the clauses one analyzed body pushed, by clause index.
type BodyClauses = (LocalDefId, std::ops::Range<usize>);

/// What a call of a logic function is known to have ([`Analyzer::logic_fn_call_facts`]): the facts
/// of its result type `ret` outside sequences' elements, and `elem_law`, those of the elements under
/// their premise ([`Analyzer::logic_fn_elem_law`]), a formula over the function's parameters.
struct LogicFnResult {
    ret: rty::Type<rty::Closed>,
    elem_law: Option<chc::Formula>,
}

/// The body of the clauses pushed now (`None` for no body), and the clause count when its
/// stretch began.
type BodyStretch = (Option<LocalDefId>, usize);

/// What the analysis did with the body of a function, recorded where it decides it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BodyCheck {
    /// Analyzed, over its type parameters or at an instance: its clauses are in the system.
    Checked,
    /// Not analyzed, its written contract assumed.
    Trusted(&'static str),
    /// Outside `THRUST_VERIFY_ONLY`, so not analyzed, its written contract assumed.
    Unselected(&'static str),
    /// Not analyzed for another reason.
    NotAnalyzed(&'static str),
    /// A specification function (a predicate, a formula, an extern spec), which is no code.
    Specification,
}

impl BodyCheck {
    pub fn status(self) -> &'static str {
        match self {
            BodyCheck::Checked => "checked",
            BodyCheck::Trusted(_) => "trusted",
            BodyCheck::Unselected(_) => "unselected",
            BodyCheck::NotAnalyzed(_) | BodyCheck::Specification => "not_analyzed",
        }
    }

    pub fn reason(self) -> Option<&'static str> {
        match self {
            BodyCheck::Checked => None,
            BodyCheck::Trusted(reason)
            | BodyCheck::Unselected(reason)
            | BodyCheck::NotAnalyzed(reason) => Some(reason),
            BodyCheck::Specification => Some("a specification function"),
        }
    }
}

/// Whether `expr` is the literal `true`.
fn is_true(expr: &rustc_hir::Expr<'_>) -> bool {
    let rustc_hir::ExprKind::Lit(lit) = expr.kind else {
        return false;
    };
    matches!(lit.node, rustc_ast::LitKind::Bool(true))
}

/// The span covering the code of `expr` the program writes, if a macro made `expr` from some.
fn user_span(expr: &rustc_hir::Expr<'_>) -> Option<rustc_span::Span> {
    struct Written(Option<rustc_span::Span>);
    impl<'v> rustc_hir::intravisit::Visitor<'v> for Written {
        fn visit_expr(&mut self, e: &'v rustc_hir::Expr<'v>) {
            if !e.span.from_expansion() {
                self.0 = Some(self.0.map_or(e.span, |all| all.to(e.span)));
            }
            rustc_hir::intravisit::walk_expr(self, e);
        }
    }
    let mut written = Written(None);
    rustc_hir::intravisit::Visitor::visit_expr(&mut written, expr);
    written.0
}

/// The spans of the clauses `expr` conjoins as the program writes them, but those that are
/// `true`. A macro conjoins each clause to those before it (the specification attributes
/// starting from `true`); a clause it rewrote is spanned by the code of it the program writes, or
/// else by the conjunction, which a specification attribute spans by itself.
fn written_clauses(expr: &rustc_hir::Expr<'_>) -> Vec<rustc_span::Span> {
    use rustc_hir::{BinOpKind, ExprKind};
    match expr.kind {
        ExprKind::Binary(op, before, clause)
            if expr.span.from_expansion() && op.node == BinOpKind::And =>
        {
            let this = (!is_true(clause)).then(|| user_span(clause).unwrap_or(expr.span));
            [written_clauses(before), this.into_iter().collect()].concat()
        }
        ExprKind::DropTemps(e) => written_clauses(e),
        _ if is_true(expr) => Vec::new(),
        _ => vec![user_span(expr).unwrap_or(expr.span)],
    }
}

/// The annotations a function's written contract is read from, by the spans of their companion
/// functions: `requires` and the parameters' refinements, `ensures` and the result's.
#[derive(Debug, Clone, Default)]
pub struct ContractAnnotations {
    pub requires: Vec<rustc_span::Span>,
    pub ensures: Vec<rustc_span::Span>,
    /// The refinements written in each parameter's type, by the parameter.
    pub params: BTreeMap<rty::FunctionParamIdx, Vec<rustc_span::Span>>,
}

impl<'tcx> crate::refine::TemplateRegistry for Analyzer<'tcx> {
    fn register_template<V: chc::Var>(&mut self, tmpl: rty::Template<V>) -> rty::RefinedType<V> {
        tmpl.into_refined_type(|pred_sig, args| {
            let pred_var = self.generate_pred_var(pred_sig);
            self.template_vars.insert(pred_var, args);
            if let Some(site) = self.template_site {
                self.template_sites.insert(pred_var, site);
            }
            pred_var
        })
    }
}

/// Whether `def`, or the function it is a closure in, is marked `#[thrust::split_goals]`: with
/// `THRUST_SPLIT`, each of its goals is a part of its own (see [`chc::System::goals_apart`]).
pub fn splits_goals(tcx: mir_ty::TyCtxt<'_>, def: LocalDefId) -> bool {
    let root = tcx.typeck_root_def_id(def.to_def_id());
    analyze::annot::has_thrust_attr(tcx, root, &annot::split_goals_path())
}

/// Where the analysis makes a template, and so its predicate variables: a function's contract,
/// a block's type, or the code of a block (the result of a call it makes).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TemplateSite {
    Contract(LocalDefId),
    Block(LocalDefId, BasicBlock),
    Code(LocalDefId, BasicBlock),
}

impl TemplateSite {
    pub fn def(self) -> LocalDefId {
        match self {
            TemplateSite::Contract(def)
            | TemplateSite::Block(def, _)
            | TemplateSite::Code(def, _) => def,
        }
    }
}

/// What the clauses made at a statement or terminator relate, recorded where they are made, as the
/// code alone does not tell: a call checks its arguments and may then jump into a loop.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Checks {
    /// rustc's own assertion.
    Assert,
    /// The arguments of a call, against the callee's precondition.
    Argument,
    /// The result of a call, to the type of its destination.
    CallResult,
    /// The value returned, against the function's postcondition.
    Return,
    /// The state, against the precondition of the block jumped to.
    Jump(BasicBlock),
    /// An arithmetic result, against the range of its type.
    Range,
    /// The formula of a `proof_assert!`.
    ProofAssert,
}

impl Checks {
    fn name(self) -> &'static str {
        match self {
            Checks::Assert => "assert",
            Checks::Argument => "argument",
            Checks::CallResult => "call_result",
            Checks::Return => "return",
            Checks::Jump(_) => "jump",
            Checks::Range => "range",
            Checks::ProofAssert => "proof_assert",
        }
    }

    /// Records it on the clauses made until the guard is dropped.
    pub fn record(self) -> tracing::span::EnteredSpan {
        let checks = self.name();
        match self {
            Checks::Jump(target) => {
                tracing::info_span!("check", %checks, target_index = target.as_u32())
            }
            _ => tracing::info_span!("check", %checks),
        }
        .entered()
    }

    /// The record of a clause, `None` where none was made.
    pub fn of(debug_info: &chc::DebugInfo) -> Option<Self> {
        let name = debug_info.get("checks")?;
        let target = debug_info.number("target_index");
        let jump = target.map(|target| Checks::Jump(BasicBlock::from_u32(target as u32)));
        let others = [
            Checks::Assert,
            Checks::Argument,
            Checks::CallResult,
            Checks::Return,
            Checks::Range,
            Checks::ProofAssert,
        ];
        let mut known = others.into_iter().chain(jump);
        known.find(|checks| checks.name() == name)
    }
}

impl<'tcx> Analyzer<'tcx> {
    pub fn tcx(&self) -> TyCtxt<'tcx> {
        self.tcx
    }

    /// Makes the templates made until [`Analyzer::leave_template_site`] those of `site`, and
    /// returns the site that was current.
    pub fn enter_template_site(&mut self, site: TemplateSite) -> Option<TemplateSite> {
        self.template_site.replace(site)
    }

    pub fn leave_template_site(&mut self, previous: Option<TemplateSite>) {
        self.template_site = previous;
    }

    pub fn generate_pred_var(&mut self, sig: chc::PredSig) -> chc::PredVarId {
        self.system
            .borrow_mut()
            .new_pred_var(sig, chc::DebugInfo::from_current_span())
    }

    pub fn generate_user_quantified_var(&self, name: String) -> chc::UserQuantifiedVarId {
        self.system.borrow_mut().new_named_user_quantified_var(name)
    }
}

impl<'tcx> Analyzer<'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>) -> Self {
        let pass_options = chc::passes::Options::from_env();
        chc::split_every_goal(pass_options.split_goals);
        let defs = Default::default();
        let formula_fns = Default::default();
        let system = Default::default();
        let basic_blocks = Default::default();
        let enum_defs = Default::default();
        let type_params = Default::default();
        let forall_pred_origins = Default::default();
        let pending_pred_instances = Default::default();
        let trait_laws = Default::default();
        let pending_laws = Default::default();
        Self {
            tcx,
            defs,
            formula_fns,
            lemma_variants: Default::default(),
            predicate_instances: Default::default(),
            predicate_instance_counts: Default::default(),
            defining_predicates: Default::default(),
            opaque_predicates: Default::default(),
            body_stack: Default::default(),
            body_clauses: Default::default(),
            logic_fn_check_clauses: Default::default(),
            logic_fn_results: Default::default(),
            system,
            basic_blocks,
            def_ids: did_cache::DefIdCache::new(tcx),
            enum_defs,
            type_params,
            length_vars: Default::default(),
            type_ranges: Default::default(),
            forall_pred_origins,
            pending_pred_instances,
            trait_laws,
            pending_laws,
            concrete_instances: Default::default(),
            analyzed_instances: Default::default(),
            hist_inv_relations: Default::default(),
            mutex_invariants: Default::default(),
            fn_mut_reuse: Default::default(),
            spec_assumptions: Default::default(),
            reused_generic_instances: Default::default(),
            adts_with_model_of_some_instances: Default::default(),
            fn_mut_instances_in_analysis: Default::default(),
            contract_written: Default::default(),
            per_instance_too: Default::default(),
            pass_options,
            called_fn_tys: Default::default(),
            loop_heads: Vec::new(),
            impl_methods_with_own_contract: Default::default(),
            derived_preds: Default::default(),
            inherited_laws_checked: Default::default(),
            per_instance_law_impls: Default::default(),
            instance_laws_checked: Default::default(),
            law_uses: Default::default(),
            template_site: None,
            template_vars: Default::default(),
            template_sites: Default::default(),
            contract_annotations: Default::default(),
            invariant_annotations: Default::default(),
            assumptions: Default::default(),
            trusted_bodies: Default::default(),
            stated_function_pres: Default::default(),
            body_checks: Default::default(),
            called_fns: Default::default(),
        }
    }

    pub fn def_ids(&self) -> did_cache::DefIdCache<'tcx> {
        // DefIdCache is backed by Rc
        self.def_ids.clone()
    }

    pub fn record_called_fn_ty(
        &mut self,
        key: AnalysisKey<'tcx>,
        bb: BasicBlock,
        fn_ty: rty::FunctionType,
    ) {
        self.called_fn_tys.entry((key, bb)).or_default().push(fn_ty);
    }

    pub fn called_fn_tys(&self, key: AnalysisKey<'tcx>, bb: BasicBlock) -> &[rty::FunctionType] {
        self.called_fn_tys
            .get(&(key, bb))
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    pub fn push_loop_head(&mut self, head: chc::passes::LoopHead) {
        self.loop_heads.push(head);
    }

    pub fn add_clause(&mut self, clause: chc::Clause) {
        self.system.borrow_mut().push_clause(clause);
    }

    pub fn extend_clauses(&mut self, clauses: impl IntoIterator<Item = chc::Clause>) {
        for clause in clauses {
            self.add_clause(clause);
        }
    }

    pub fn get_or_register_enum_def(&self, def_id: DefId) -> rty::EnumDatatypeDef {
        let registered = self.enum_defs.borrow().get(def_id).cloned();
        let enum_def = registered.unwrap_or_else(|| {
            let enum_def = self
                .type_builder(self.def_ids(), def_id)
                .build_enum_def(def_id);
            self.enum_defs.borrow_mut().insert(def_id, enum_def.clone());
            enum_def
        });
        if !self.enum_defs.borrow_mut().declare(def_id) {
            return enum_def;
        }

        tracing::debug!(def_id = ?def_id, enum_def = ?enum_def, "register_enum_def");
        let ctors = enum_def
            .variants
            .iter()
            .map(|v| chc::DatatypeCtor {
                symbol: v.name.clone(),
                selectors: v
                    .field_tys
                    .clone()
                    .into_iter()
                    .enumerate()
                    .map(|(idx, ty)| chc::DatatypeSelector {
                        symbol: chc::DatatypeSymbol::new(format!("_get{}.{}", v.name, idx)),
                        sort: ty.to_sort(),
                    })
                    .collect(),
                discriminant: v.discr.clone(),
            })
            .collect();
        let datatype = chc::Datatype {
            symbol: enum_def.name.clone(),
            params: enum_def.ty_params,
            ctors,
        };
        self.system.borrow_mut().datatypes.push(datatype);

        enum_def
    }

    /// Registers the enums that occur in `tys`, in the order they are visited: that order reaches
    /// the emitted datatype declarations.
    pub fn register_enum_defs(
        &self,
        tys: impl IntoIterator<Item = mir_ty::Ty<'tcx>>,
        builder: TypeBuilder<'tcx>,
    ) {
        use mir_ty::{TypeSuperVisitable as _, TypeVisitable as _};
        struct EnumCollector<'tcx> {
            tcx: TyCtxt<'tcx>,
            builder: TypeBuilder<'tcx>,
            enums: rustc_data_structures::fx::FxIndexSet<DefId>,
            visited: HashSet<mir_ty::Ty<'tcx>>,
        }
        impl<'tcx> mir_ty::TypeVisitor<TyCtxt<'tcx>> for EnumCollector<'tcx> {
            fn visit_ty(&mut self, ty: mir_ty::Ty<'tcx>) {
                let ty = self.builder.resolve_model_ty(ty);
                // Each type once: the const argument of a model such as `UIntN<64>` has type
                // `usize`, whose model is that type again.
                if !self.visited.insert(ty) {
                    return;
                }
                if let mir_ty::TyKind::Adt(def, args) = ty.kind() {
                    if def.is_enum() {
                        self.enums.insert(def.did());
                    }
                    for field in def.all_fields() {
                        field.ty(self.tcx, args).visit_with(self);
                    }
                }
                ty.super_visit_with(self);
            }
        }
        let mut visitor = EnumCollector {
            tcx: self.tcx,
            builder,
            enums: Default::default(),
            visited: HashSet::new(),
        };
        for ty in tys {
            ty.visit_with(&mut visitor);
        }
        for def_id in visitor.enums {
            self.get_or_register_enum_def(def_id);
        }
    }

    /// Builds the types whose facts the values of a type parameter have at an instance, for the
    /// function of `builder` ([`Self::facts_ty`]).
    pub fn array_length_types(&self, builder: &TypeBuilder<'tcx>) -> ArrayLengthTypes<'tcx> {
        ArrayLengthTypes::new(builder)
    }

    /// Builds the types whose facts a value of a run is known to have, likewise
    /// ([`ArrayLengthTypes::of_run_values`]).
    pub fn run_value_types(&self, builder: &TypeBuilder<'tcx>) -> ArrayLengthTypes<'tcx> {
        ArrayLengthTypes::of_run_values(builder)
    }

    /// The values of the locals `locals` in a body of the function of `builder`, which a run
    /// computed, as members of the ranges of variables over type parameters.
    pub fn values_of_run(
        &self,
        builder: &TypeBuilder<'tcx>,
        locals: &IndexVec<mir::Local, mir::LocalDecl<'tcx>>,
    ) -> rty::ValuesOfRun<mir::Local> {
        let types = self.run_value_types(builder);
        let tys = locals.iter_enumerated().filter_map(|(local, decl)| {
            let ty = types.build(decl.ty)?;
            Some((local, ty.strip_refinement()))
        });
        let tys: Vec<_> = tys.collect();
        let ranges = Rc::clone(&self.type_ranges);
        rty::ValuesOfRun::new(tys, types.enum_payloads(), ranges, &self.enum_defs)
    }

    /// Declares `ranges`, those of variables over type parameters, with what is known to be in each.
    pub fn register_type_ranges(
        &self,
        ranges: Vec<rty::TypeRange>,
        defs: &dyn rty::EnumDefProvider,
    ) {
        for range in ranges {
            if !self.type_ranges.borrow_mut().insert(range.clone()) {
                continue;
            }
            let fresh = || self.generate_user_quantified_var("a value in a type range".to_owned());
            let law = range.law(fresh, defs);
            let mut system = self.system.borrow_mut();
            system.register_type_range(range.pred(), law);
        }
    }

    /// The type whose facts the values written at the type `written` have where its type parameters
    /// stand for `args`, given `model_ty`, the type that `written` is there: `model_ty` with the
    /// type that stands for `T` in place of its model, for a `T::Ty` and a `Ghost<T>`. A proof over
    /// `T` takes a value of `T::Ty` for a value of `T`, and the model of a type may have fewer facts
    /// than the type: that of `[X; N]` is a sequence of any length, also inside another type. Every
    /// variable that ranges over the values of a type parameter takes its facts from here, built by
    /// `types`: a binder of a formula, a law's variable and one of `use_lemma!(forall(..))`; and an
    /// argument passed at such a type is required to have them. `None` when `types` cannot give the
    /// lengths of its arrays.
    pub fn facts_ty(
        &self,
        types: &ArrayLengthTypes<'tcx>,
        written: mir_ty::Ty<'tcx>,
        args: mir_ty::GenericArgsRef<'tcx>,
        model_ty: &rty::Type<rty::Closed>,
    ) -> Option<rty::Type<rty::Closed>> {
        let ty = types.build_at(written, args)?;
        (ty.to_sort() == model_ty.to_sort()).then(|| ty.strip_refinement())
    }

    /// The type `ty`, written in `def_id`, before the type parameters are instantiated, with `!` for
    /// them.
    pub fn uninstantiated_ty(&self, def_id: DefId, ty: mir_ty::Ty<'tcx>) -> rty::Type<rty::Closed> {
        let typing_env = mir_ty::TypingEnv::post_analysis(self.tcx, def_id);
        let ty = self
            .tcx
            .try_normalize_erasing_regions(typing_env, ty)
            .unwrap_or(ty);
        self.type_builder(self.def_ids(), def_id)
            .erasing_params()
            .build(ty)
            .strip_refinement()
    }

    /// [`Self::facts_ty`] of each parameter of `def_id`, whose types at `args` are those of `params`;
    /// the error is the type at `args` of a parameter that has none.
    pub fn facts_tys_of_params<T>(
        &self,
        types: &ArrayLengthTypes<'tcx>,
        def_id: DefId,
        args: mir_ty::GenericArgsRef<'tcx>,
        params: &IndexVec<rty::FunctionParamIdx, rty::RefinedType<T>>,
    ) -> IndexVec<rty::FunctionParamIdx, Result<rty::Type<rty::Closed>, mir_ty::Ty<'tcx>>>
    where
        T: chc::Var,
    {
        let sig = self.tcx.fn_sig(def_id).instantiate_identity();
        let sig = self.tcx.instantiate_bound_regions_with_erased(sig);
        let tys = params.iter().enumerate().map(|(idx, param)| {
            let model_ty = param.ty.clone().strip_refinement();
            let Some(written) = sig.inputs().get(idx) else {
                return Ok(model_ty);
            };
            self.facts_ty(types, *written, args, &model_ty)
                .ok_or_else(|| mir_ty::EarlyBinder::bind(*written).instantiate(self.tcx, args))
        });
        tys.collect()
    }

    /// The premise under which a law or a lemma over a parameter holds of `value`, of sort-giving
    /// type `model_ty` ([`rty::premise_formula`]). `facts_ty` is the parameter's of
    /// [`Self::facts_tys_of_params`]; where it is an error, `value` has the facts of a binding and is
    /// in the range of that type.
    pub fn premise_of_param<V: chc::Var>(
        &self,
        facts_ty: &Result<rty::Type<rty::Closed>, mir_ty::Ty<'tcx>>,
        model_ty: &rty::Type<rty::Closed>,
        value: chc::Term<V>,
        mut fresh: impl FnMut() -> chc::UserQuantifiedVarId,
        defs: &dyn rty::EnumDefProvider,
    ) -> Option<(rty::QuantifiedVars, chc::Formula<V>)> {
        let (premise, ranges) = match facts_ty {
            Ok(ty) => rty::premise_formula(ty, value, fresh, defs),
            Err(ty) => {
                let binding =
                    rty::int_range_type_formula(model_ty, value.clone(), &mut fresh, defs);
                let (in_range, ranges) =
                    rty::range_of_unknown_facts(model_ty, ty.to_string(), value);
                let premise = match binding {
                    Some((vars, facts)) => (vars, facts.and(in_range)),
                    None => (Vec::new(), in_range),
                };
                (Some(premise), ranges)
            }
        };
        self.register_type_ranges(ranges, defs);
        premise
    }

    pub fn register_def(&mut self, def_id: DefId, rty: rty::RefinedType, spec: Option<LocalDefId>) {
        tracing::info!(def_id = ?def_id, rty = %rty.display(), "register_def");
        if let Some(spec) = spec {
            self.reject_second_contract(def_id, spec);
        }
        self.defs.insert(def_id, DefTy::Concrete(rty, spec));
    }

    /// The defs that carry the contracts registered for `def_id`: the def itself, or its extern
    /// specs.
    fn contract_carriers(&self, def_id: DefId) -> Vec<LocalDefId> {
        match self.defs.get(&def_id) {
            None => Vec::new(),
            Some(DefTy::Concrete(_, spec)) => spec.iter().copied().collect(),
            Some(DefTy::Generic(generic)) => vec![generic.local_def_id],
            Some(DefTy::Deferred(specs)) => specs.iter().map(|spec| spec.local_def_id).collect(),
        }
    }

    /// Stops when `target_def_id` already has a contract that covers every instance the one
    /// `carrier` gives it would, and one of the two is an extern spec: an instance takes at most
    /// one contract. Deferred specs, which cover only the instances their calls match, are
    /// checked against one another by [`extern_spec::specs_overlap`] instead.
    fn reject_second_contract(&self, target_def_id: DefId, carrier: LocalDefId) {
        let is_spec = |def: LocalDefId| def.to_def_id() != target_def_id;
        let first = self
            .contract_carriers(target_def_id)
            .into_iter()
            .find(|first| *first != carrier && (is_spec(*first) || is_spec(carrier)));
        if let Some(first) = first {
            self.report_overlapping_specs(target_def_id, first, carrier);
        }
    }

    fn report_overlapping_specs(
        &self,
        target_def_id: DefId,
        first: LocalDefId,
        second: LocalDefId,
    ) -> ! {
        let span = self
            .tcx
            .def_ident_span(second)
            .unwrap_or_else(|| self.tcx.def_span(second));
        let (first, second, target) = (
            self.tcx.def_path_str(first),
            self.tcx.def_path_str(second),
            self.tcx.def_path_str(target_def_id),
        );
        let message = if self
            .tcx
            .generics_of(target_def_id)
            .requires_monomorphization(self.tcx)
        {
            format!(
                "the extern specs `{first}` and `{second}` of `{target}` both cover some of its \
                 instances; an instance takes at most one extern spec, so write one spec, over a \
                 spec trait where the contracts differ by type"
            )
        } else {
            format!(
                "`{target}` already has a contract, from `{first}`, and `{second}` would be a \
                 second one; a function takes one contract, so state a contract that only one \
                 proof needs on a local wrapper of it"
            )
        };
        self.tcx.dcx().span_fatal(span, message)
    }

    pub fn register_impl_method_with_own_contract(&mut self, def_id: DefId) {
        self.impl_methods_with_own_contract.insert(def_id);
    }

    /// Whether `def_id` is a local method of a trait impl with a contract of its own. A call
    /// resolved to it uses that contract, which the trait does not write as well
    /// (`check_impl_contracts` in [`crate_`]); one without its own contract takes the trait's.
    pub fn has_own_impl_contract(&self, def_id: DefId) -> bool {
        self.impl_methods_with_own_contract.contains(&def_id)
    }

    /// Whether a call of the trait method `def_id` that resolves to `resolved_def_id` is typed
    /// with the trait method's contract: `resolved_def_id` is a local impl method without a
    /// contract of its own, and the trait writes one.
    pub fn takes_trait_contract(&self, def_id: DefId, resolved_def_id: DefId) -> bool {
        resolved_def_id != def_id
            && resolved_def_id.is_local()
            && !self.has_own_impl_contract(resolved_def_id)
            && self.trait_method_contract_written(def_id)
    }

    /// Whether a `pre!` (`names_precondition`) or a `post!` of the trait method `def_id` reads the
    /// contract the trait writes. `#[thrust::callable]` on a std trait's spec gives the precondition
    /// and leaves the postcondition to the impls.
    pub fn names_trait_contract(&self, def_id: DefId, names_precondition: bool) -> bool {
        self.trait_method_contract_written(def_id)
            && (names_precondition || !self.trait_specs_leave_contract_to_impls(def_id))
    }

    /// The functions whose contract a `pre!`/`post!` naming the trait method `def_id` at `args`
    /// reads when the path resolves to `instance`, the first that covers `args`: with
    /// `trait_first` ([`Self::names_trait_contract`]) the contract the trait writes, which it reads
    /// at a type parameter as well, so that a formula proved there means the same at the instance;
    /// then the impl's (an extern spec of a std impl, a local impl method's contract, or the type
    /// inferred for it). A call at the instance takes the impl's first, which may say more. Where
    /// the trait leaves the postcondition to its impls, a type parameter has an unknown one, and
    /// the instance the impl's. An impl of another crate is checked by nothing, so the trait's
    /// contract does not describe it.
    pub fn named_contract_sources(
        &self,
        def_id: DefId,
        args: mir_ty::GenericArgsRef<'tcx>,
        instance: mir_ty::Instance<'tcx>,
        trait_first: bool,
    ) -> Vec<(DefId, mir_ty::GenericArgsRef<'tcx>)> {
        let resolved = instance.def_id();
        let of_trait = (def_id, args);
        let of_impl = (resolved, instance.args);
        if resolved == def_id {
            return vec![of_trait];
        }
        if is_unchecked_foreign_impl(self.tcx, def_id, resolved) {
            return vec![of_impl];
        }
        if trait_first {
            vec![of_trait, of_impl]
        } else {
            vec![of_impl, of_trait]
        }
    }

    /// The roots of a walk over what the crate can run: `roots`, the runtime's `start` at `main`'s
    /// return type, the instances of generic defs Thrust analyzed or reused a contract at whose
    /// def `verified` holds of, and the calls the generic bodies `generic_roots` make at concrete
    /// arguments.
    pub fn walk_roots(
        &self,
        roots: Vec<mir_ty::Instance<'tcx>>,
        generic_roots: Vec<DefId>,
        verified: impl Fn(DefId) -> bool,
    ) -> Vec<mir_ty::Instance<'tcx>> {
        let verified_instances = self
            .reused_and_analyzed_instances()
            .into_iter()
            .filter(|instance| verified(instance.def_id()));
        roots
            .into_iter()
            .chain(self.start_instance())
            .chain(verified_instances)
            .chain(
                generic_roots
                    .into_iter()
                    .flat_map(|def_id| self.concrete_mentions(def_id)),
            )
            .collect()
    }

    /// Whether `instance` is of a generic def, whose body runs code its arguments choose. A
    /// closure is as generic as the function it is written in; its own synthetic parameters are
    /// fixed by that function.
    fn is_generic(&self, instance: mir_ty::Instance<'tcx>) -> bool {
        let root = self.tcx.typeck_root_def_id(instance.def_id());
        self.tcx
            .generics_of(root)
            .requires_monomorphization(self.tcx)
    }

    /// The functions `instance`'s body uses.
    fn callees(&self, instance: mir_ty::Instance<'tcx>) -> Vec<mir_ty::Instance<'tcx>> {
        use rustc_middle::mir::mono::{CollectionMode, MonoItem};

        let (used, _) = self
            .tcx
            .items_of_instance((instance, CollectionMode::UsedItems));
        used.iter()
            .filter_map(|item| match item.node {
                MonoItem::Fn(callee) => Some(callee),
                _ => None,
            })
            .collect()
    }

    /// The `start` lang item at `main`'s return type, which runs `main` and reports what it
    /// returns (`Termination::report`, which prints an `Err` with `Debug`), as rustc's collector
    /// roots it.
    fn start_instance(&self) -> Option<mir_ty::Instance<'tcx>> {
        let (main, _) = self.tcx.entry_fn(())?;
        let start = self.tcx.lang_items().start_fn()?;
        let ret = self.tcx.fn_sig(main).instantiate_identity().output();
        let ret = self.tcx.instantiate_bound_regions_with_erased(ret);
        let args = self.tcx.mk_args(&[ret.into()]);
        let typing_env = mir_ty::TypingEnv::fully_monomorphized();
        mir_ty::Instance::try_resolve(self.tcx, typing_env, start, args)
            .ok()
            .flatten()
    }

    /// The instances of generic defs that Thrust analyzed, or whose contract it reused, at
    /// concrete arguments.
    fn reused_and_analyzed_instances(&self) -> Vec<mir_ty::Instance<'tcx>> {
        use mir_ty::TypeVisitableExt as _;

        let typing_env = mir_ty::TypingEnv::fully_monomorphized();
        self.reused_generic_instances
            .borrow()
            .iter()
            .map(|(def_id, args, _)| (*def_id, *args))
            .chain(self.analyzed_instances.borrow().iter().copied())
            .filter(|(_, args)| !args.has_param())
            .filter_map(|(def_id, args)| {
                let args = body_args(self.tcx, def_id, args);
                mir_ty::Instance::try_resolve(self.tcx, typing_env, def_id, args)
                    .ok()
                    .flatten()
            })
            .collect()
    }

    /// The functions and drop glue a generic body mentions at concrete arguments, which are the
    /// same at every instance of it.
    fn concrete_mentions(&self, def_id: DefId) -> Vec<mir_ty::Instance<'tcx>> {
        use mir_ty::TypeVisitableExt as _;
        use rustc_middle::mir::MentionedItem;

        let typing_env = mir_ty::TypingEnv::fully_monomorphized();
        let body = self.tcx.optimized_mir(def_id);
        body.mentioned_items()
            .iter()
            .filter_map(|item| match item.node {
                MentionedItem::Fn(ty) if !ty.has_param() => {
                    let mir_ty::FnDef(callee, args) = *ty.kind() else {
                        return None;
                    };
                    mir_ty::Instance::try_resolve(self.tcx, typing_env, callee, args)
                        .ok()
                        .flatten()
                }
                MentionedItem::Drop(ty) if !ty.has_param() => {
                    Some(mir_ty::Instance::resolve_drop_in_place(self.tcx, ty))
                }
                _ => None,
            })
            .collect()
    }

    /// Whether the body of `instance` is followed: not a virtual call or an intrinsic, which have
    /// none, not a foreign item, and one whose MIR is available.
    fn runs_body(&self, instance: mir_ty::Instance<'tcx>) -> bool {
        let def_id = instance.def_id();
        match instance.def {
            mir_ty::InstanceKind::Virtual(..) | mir_ty::InstanceKind::Intrinsic(_) => false,
            mir_ty::InstanceKind::Item(_) => {
                !self.tcx.is_foreign_item(def_id) && self.tcx.is_mir_available(def_id)
            }
            _ => true,
        }
    }

    /// Whether `def_id` is a trait's `#[thrust_macros::predicate(derived)]`. Stops if the marker
    /// is on anything but a trait item.
    pub fn is_derived_predicate(&self, def_id: DefId) -> bool {
        let derived =
            analyze::annot::has_thrust_attr(self.tcx, def_id, &analyze::annot::derived_path());
        if derived && self.tcx.trait_of_assoc(def_id).is_none() {
            self.tcx.dcx().span_fatal(
                self.tcx.def_span(def_id),
                format!(
                    "`#[thrust_macros::predicate(derived)]` declares a trait's predicate that an \
                     impl may leave out, but `{}` is not declared in a trait",
                    self.tcx.def_path_str(def_id)
                ),
            );
        }
        derived
    }

    /// Declares `symbol`, the derived predicate `pred_def_id` of a trait, at the impl the
    /// trait arguments of `generic_args` select.
    pub fn declare_derived_pred(
        &self,
        symbol: chc::UserDefinedPred,
        sig: chc::UserDefinedPredSig,
        pred_def_id: DefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        owner_fn_id: DefId,
    ) {
        let per_instance = self.per_instance_generics();
        let at = derived_pred::DerivedAt::new(self.tcx, pred_def_id, generic_args, per_instance)
            .unwrap_or_else(|| {
                self.tcx.dcx().span_fatal(
                    self.tcx.def_span(owner_fn_id),
                    format!(
                        "the derived predicate `{}` is left undefined by a generic impl, which \
                         needs each instance analyzed (`THRUST_PER_INSTANCE_GENERICS=1`); define \
                         it in the impl",
                        self.tcx.def_path_str_with_args(pred_def_id, generic_args)
                    ),
                )
            });
        self.system
            .borrow_mut()
            .push_derived_pred(symbol.clone(), sig);
        self.derived_preds.borrow_mut().insert(symbol, at);
    }

    /// Whether `def_id` is a `#[thrust::law]` declared in a local trait.
    fn is_trait_law(&self, def_id: DefId) -> bool {
        self.tcx.trait_of_assoc(def_id).is_some_and(|t| {
            self.trait_laws
                .borrow()
                .get(&t)
                .is_some_and(|laws| laws.contains(&def_id))
        })
    }

    /// Records that the trait law `law`, inherited by `impl_def_id`, was checked for it.
    pub fn inherited_law_checked(&self, impl_def_id: DefId, law: DefId) {
        self.inherited_laws_checked
            .borrow_mut()
            .insert((impl_def_id, law));
    }

    /// Records that the trait law `law` was checked at the trait arguments `trait_args`.
    pub fn instance_law_checked(&self, law: DefId, trait_args: mir_ty::GenericArgsRef<'tcx>) {
        self.instance_laws_checked
            .borrow_mut()
            .insert((law, self.tcx.erase_regions(trait_args)));
    }

    /// The uses of trait laws' contracts recorded so far, as (law, arguments).
    pub fn law_uses(&self) -> Vec<(DefId, mir_ty::GenericArgsRef<'tcx>)> {
        self.law_uses.borrow().clone()
    }

    /// Whether a predicate the refinements of `rty` apply is derived, directly or through a
    /// definition, or not defined yet.
    pub fn may_apply_derived<FV>(&self, rty: &rty::RefinedType<FV>) -> bool {
        let system = self.system.borrow();
        let mut found = false;
        rty.any_pred(&mut |pred| {
            if let chc::Pred::UserDefined(p) = pred {
                found |= system.reaches_derived(p);
            }
            found
        });
        found
    }

    /// Stops if a derived predicate, or a predicate whose definition depends on one, appears in a
    /// contract Thrust does not check against a body; see [`derived_pred`].
    pub fn check_derived_predicates(&self) {
        derived_pred::check_law_uses(
            self.tcx,
            &self.per_instance_law_impls,
            &self.law_uses.borrow(),
            &self.instance_laws_checked.borrow(),
        );
        let derived = self.derived_preds.borrow();
        if derived.is_empty() {
            return;
        }
        let closure_contract_fns = [
            self.def_ids.closure_precondition(),
            self.def_ids.closure_postcondition(),
            self.def_ids.closure_hist_inv(),
        ];
        derived_pred::check_assumptions(
            self.tcx,
            &derived,
            &self.assumptions,
            closure_contract_fns,
        );
        derived_pred::check(
            self.tcx,
            &derived,
            &self.body_checks,
            &self.trait_laws.borrow(),
            &self.inherited_laws_checked.borrow(),
            &self.per_instance_law_impls,
            closure_contract_fns,
        );
    }

    pub fn impl_methods_with_own_contract(&self) -> Vec<DefId> {
        self.impl_methods_with_own_contract
            .iter()
            .copied()
            .collect()
    }

    pub fn register_deferred_def(
        &mut self,
        target_def_id: DefId,
        local_def_id: LocalDefId,
        target_args: Option<mir_ty::GenericArgsRef<'tcx>>,
    ) {
        self.register_deferred_def_impl(
            target_def_id,
            local_def_id,
            target_args,
            DeferredDefMode::Analyze,
        );
    }

    pub fn register_deferred_def_without_analysis(
        &mut self,
        target_def_id: DefId,
        local_def_id: LocalDefId,
        target_args: Option<mir_ty::GenericArgsRef<'tcx>>,
    ) {
        self.register_deferred_def_impl(
            target_def_id,
            local_def_id,
            target_args,
            DeferredDefMode::NoAnalyze,
        );
    }

    fn register_deferred_def_impl(
        &mut self,
        target_def_id: DefId,
        local_def_id: LocalDefId,
        target_args: Option<mir_ty::GenericArgsRef<'tcx>>,
        mode: DeferredDefMode,
    ) {
        tracing::info!(
            ?target_def_id,
            ?local_def_id,
            ?target_args,
            ?mode,
            "register_deferred_def"
        );
        let spec = DeferredDefTy {
            local_def_id,
            cache: Rc::new(RefCell::new(HashMap::new())),
            mode,
            target_args,
        };
        if !matches!(
            self.defs.get(&target_def_id),
            None | Some(DefTy::Deferred(_))
        ) {
            self.reject_second_contract(target_def_id, local_def_id);
        }
        if let Some(DefTy::Deferred(specs)) = self.defs.get(&target_def_id) {
            if let Some(other) = specs
                .iter()
                .find(|other| extern_spec::specs_overlap(self.tcx, other, &spec))
            {
                self.report_overlapping_specs(target_def_id, other.local_def_id, local_def_id);
            }
        }
        if let DefTy::Deferred(specs) = self
            .defs
            .entry(target_def_id)
            .or_insert_with(|| DefTy::Deferred(Vec::new()))
        {
            specs.push(spec);
        }
    }

    pub fn register_generic_def(
        &mut self,
        target_def_id: DefId,
        local_def_id: LocalDefId,
        target_args: Option<mir_ty::GenericArgsRef<'tcx>>,
        rty: Option<rty::RefinedType>,
        target_takes_ghost_consts: bool,
    ) {
        tracing::info!(?target_def_id, ?local_def_id, ?rty, "register_generic_def");
        self.reject_second_contract(target_def_id, local_def_id);
        self.defs.insert(
            target_def_id,
            DefTy::Generic(GenericDefTy {
                rty,
                local_def_id,
                cache: Rc::new(RefCell::new(HashMap::new())),
                target_args,
                target_takes_ghost_consts,
            }),
        );
    }

    /// Whether a generic def with a body is analyzed at each instance a call reaches rather than
    /// once over its type parameters: when `THRUST_PER_INSTANCE_GENERICS=1` asks for it, in a
    /// crate with an `Invariant` impl, where a contract established over type parameters lacks
    /// the invariant's conjuncts at an instance that holds the type (`invariant_args`), and in a
    /// crate with locks, where a body analyzed over type parameters does not show the
    /// `MutexGuard`s it releases at an instance ([`mutex`]).
    pub fn per_instance_generics(&self) -> bool {
        crate_::per_instance_generics_requested()
            || self.crate_type_invariant().is_some()
            || self.crate_locks_mutexes()
    }

    /// Analyzes the generic def `def_id`, verified once over its type parameters, at each instance
    /// a call reaches as well ([`Analyzer::per_instance_generics`]).
    pub fn analyze_per_instance_too(&mut self, def_id: DefId) {
        self.per_instance_too.insert(def_id);
    }

    /// Whether the trait method `def_id` has a trait-level contract that leaves nothing to
    /// inference: written `requires` and `ensures` (or `#[thrust::callable]`), refinements of
    /// both its parameters and its result, or an extern spec. A method of another crate has its
    /// spec or none. A contract inferred from a default body is not the type of an impl that
    /// overrides the method, so such a method is called at a type parameter with the
    /// unspecified type, and at an impl with the impl's own type.
    pub fn trait_method_contract_written(&self, def_id: DefId) -> bool {
        let Some(local_def_id) = def_id.as_local() else {
            return true;
        };
        let has_spec = match self.defs.get(&def_id) {
            Some(DefTy::Generic(generic)) => generic.local_def_id != local_def_id,
            Some(DefTy::Deferred(specs)) => {
                specs.iter().any(|spec| spec.local_def_id != local_def_id)
            }
            _ => false,
        };
        has_spec || self.contract_written(local_def_id)
    }

    /// Whether the contract written on `local_def_id` leaves nothing to inference: `requires` and
    /// `ensures` (the macros write both when either is written), `#[thrust::callable]` or
    /// `#[thrust::unreachable]`, or
    /// refinements of both a parameter and the result. A refinement of only the parameters or
    /// only the result leaves the other side to inference, so it counts as not written.
    pub fn contract_written(&self, local_def_id: LocalDefId) -> bool {
        if let Some(written) = self.contract_written.borrow().get(&local_def_id) {
            return *written;
        }
        let callable = analyze::annot::has_thrust_attr(
            self.tcx,
            local_def_id.to_def_id(),
            &analyze::annot::callable_path(),
        ) || is_taken_as_unreachable(self.tcx, local_def_id.to_def_id());
        let has_path = |path: &[Symbol]| self.extract_path_with_attr(local_def_id, path).is_some();
        let refinements = self.extract_refinement_paths(local_def_id);
        let refines = |is_ret: bool| {
            refinements.iter().any(|(position, _, _)| {
                position
                    .steps()
                    .first()
                    .is_some_and(|step| matches!(step, rty::TypePositionStep::Return) == is_ret)
            })
        };
        let pre = has_path(&analyze::annot::requires_path_path()) || refines(false);
        let post = has_path(&analyze::annot::ensures_path_path()) || refines(true);
        let written = callable || (pre && post);
        self.contract_written
            .borrow_mut()
            .insert(local_def_id, written);
        written
    }

    pub fn concrete_def_ty(&self, def_id: DefId) -> Option<&rty::RefinedType> {
        self.defs.get(&def_id).and_then(|def_ty| match def_ty {
            DefTy::Concrete(rty, _) => Some(rty),
            DefTy::Generic(GenericDefTy { rty, .. }) => rty.as_ref(),
            DefTy::Deferred(_) => None,
        })
    }

    /// Whether the calls of `def_id` at all its instances share one type: a function that is not
    /// generic, or one whose signature and bounds do not depend on its type parameters.
    pub fn has_one_type(&self, def_id: DefId) -> bool {
        matches!(self.defs.get(&def_id), Some(DefTy::Concrete(..)))
    }

    /// The types that the functions analyzed so far have of the function or closure `instance`: one
    /// for each function its body was analyzed for.
    pub fn fn_tys_at(&self, instance: mir_ty::Instance<'tcx>) -> Vec<AnalyzedFnTy<'tcx>> {
        let typing_env = mir_ty::TypingEnv::fully_monomorphized();
        let is_at_instance = |key: &InstantiationKey<'tcx>| {
            let args = body_args(self.tcx, instance.def_id(), key.generic_args);
            normalize(self.tcx, typing_env, args) == instance.args
        };
        let at_instance = |cache: &RefCell<HashMap<InstantiationKey<'tcx>, rty::RefinedType>>| {
            let cache = cache.borrow();
            let mut tys: Vec<_> = cache
                .iter()
                .filter(|(key, _)| is_at_instance(key))
                .collect();
            tys.sort_by_key(|(key, _)| self.tcx.def_path_hash(key.caller_def_id));
            tys.into_iter()
                .map(|(key, ty)| (key.generic_args, key.caller_def_id, ty.clone()))
                .collect::<Vec<_>>()
        };
        let tys = match self.defs.get(&instance.def_id()) {
            None => Vec::new(),
            Some(DefTy::Concrete(ty, _)) => {
                vec![(instance.args, instance.def_id(), ty.clone())]
            }
            Some(DefTy::Generic(generic)) => at_instance(&generic.cache),
            Some(DefTy::Deferred(specs)) => specs
                .iter()
                .flat_map(|spec| at_instance(&spec.cache))
                .collect(),
        };
        tys.into_iter()
            .filter_map(|(args, analyzed_for, ty)| {
                let ty = ty.ty.as_function()?.clone();
                Some(AnalyzedFnTy {
                    args,
                    analyzed_for,
                    ty,
                })
            })
            .collect()
    }

    // TODO: Remove this cache-only accessor together with
    // `local_def::Analyzer::precompute_callable_param_contracts` once `def_ty_with_args` can be
    // used from formula translation without requiring `&mut Analyzer`.
    pub fn known_function_ty_with_args(
        &self,
        def_id: DefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        caller_def_id: DefId,
    ) -> Option<rty::FunctionType> {
        // The arguments are in the caller's parameter space.
        let type_builder = self.type_builder(self.def_ids(), caller_def_id);
        let key = InstantiationKey {
            generic_args,
            caller_def_id,
            contract_of: None,
        };
        let mut def_ty = match self.defs.get(&def_id)? {
            DefTy::Concrete(rty, _) => rty.clone(),
            DefTy::Generic(generic) => generic.cache.borrow().get(&key)?.clone(),
            DefTy::Deferred(specs) => specs.iter().find_map(|spec| {
                let (spec_args, _) = self.covered_spec_args(spec, generic_args, caller_def_id)?;
                let key = InstantiationKey {
                    generic_args: spec_args,
                    caller_def_id,
                    contract_of: None,
                };
                spec.cache.borrow().get(&key).cloned()
            })?,
        };
        def_ty.instantiate_ty_params(
            generic_args
                .types()
                .map(|ty| type_builder.build(ty))
                .collect(),
        );
        def_ty.ty.as_function().cloned()
    }

    /// The predicate symbol for a call to the predicate `def_id` at `generic_args`, made from
    /// `owner_fn_id`. A logic function is instantiated the same way.
    ///
    /// A predicate with a Rust body is defined once per instantiation. When the arguments still
    /// mention type parameters, those belong to `owner_fn_id` and translate to its forall sorts,
    /// so the instance is keyed by the owner as well.
    ///
    /// Defining an instance first defines the instances its body calls (`Take<I>::completed`
    /// calls `I::completed`), so this recurses with the nesting of the type. It grows the stack
    /// on demand, as the translation of each expression does, because the definition's own
    /// recursion over the body's formula (converting it, then substituting its variables) runs
    /// on top of the expression translation that reached this call.
    pub fn predicate_with_args(
        &self,
        def_id: DefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        owner_fn_id: DefId,
    ) -> chc::UserDefinedPred {
        rustc_data_structures::stack::ensure_sufficient_stack(|| {
            self.predicate_with_args_inner(def_id, generic_args, owner_fn_id)
        })
    }

    fn predicate_with_args_inner(
        &self,
        def_id: DefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        owner_fn_id: DefId,
    ) -> chc::UserDefinedPred {
        let Some(local_def_id) = def_id
            .as_local()
            .filter(|id| self.formula_fns.contains_key(id))
        else {
            return self.user_defined_pred_at_args(def_id, generic_args, owner_fn_id);
        };
        use mir_ty::TypeVisitableExt as _;
        let key = (
            def_id,
            generic_args,
            generic_args.has_param().then_some(owner_fn_id),
        );
        if let Some(pred) = self.predicate_instances.borrow().get(&key) {
            let defining = self.defining_predicates.borrow();
            if defining.contains(&key) && defining.last() != Some(&key) {
                self.tcx.dcx().span_fatal(
                    self.tcx.def_span(def_id),
                    "a predicate or logic function is called from a function or variant it calls, which is not supported",
                );
            }
            return pred.clone();
        }
        self.refuse_growing_instance(def_id, generic_args);
        // Numbered among the predicate's own instances, so that the name does not change with
        // the instances of other predicates.
        let earlier_instances = {
            let mut counts = self.predicate_instance_counts.borrow_mut();
            let count = counts.entry(def_id).or_default();
            *count += 1;
            *count - 1
        };
        let pred = chc::UserDefinedPred::new(format!(
            "{}_{}",
            refine::user_defined_pred(self.tcx, def_id),
            earlier_instances,
        ))
        .named(self.tcx.def_path_str(def_id));
        self.predicate_instances
            .borrow_mut()
            .insert(key, pred.clone());
        if analyze::annot::has_thrust_attr(self.tcx, def_id, &analyze::annot::opaque_path()) {
            self.opaque_predicates
                .borrow_mut()
                .push((pred.clone(), local_def_id));
        }

        self.defining_predicates.borrow_mut().push(key);
        let formula_fn = self
            .formula_fn_with_args(local_def_id, generic_args, owner_fn_id)
            .unwrap();
        let type_builder = self.type_builder(self.def_ids(), owner_fn_id);
        self.register_enum_defs(
            formula_fn
                .params()
                .iter()
                .copied()
                .chain(std::iter::once(formula_fn.ret())),
            type_builder.clone(),
        );
        let arg_sorts: IndexVec<chc::TermVarIdx, chc::Sort> = formula_fn
            .params()
            .iter()
            .map(|ty| type_builder.build(*ty).to_sort())
            .collect();
        match formula_fn.body() {
            annot_fn::FormulaFnBody::Formula(formula) => {
                self.system.borrow_mut().push_pred_define_formula(
                    pred.clone(),
                    arg_sorts,
                    formula
                        .clone()
                        .map_var(|idx| chc::TermVarIdx::from(idx.index())),
                )
            }
            annot_fn::FormulaFnBody::Term(term) => {
                let body = term
                    .clone()
                    .map_var(|idx| chc::TermVarIdx::from(idx.index()));
                // Without a parent: the first use of the instance, wherever it is, defines it.
                let definition = tracing::info_span!(
                    parent: None,
                    "logic_fn_definition",
                    def = %self.tcx.def_path_str(local_def_id),
                    def_index = local_def_id.local_def_index.as_u32()
                );
                let (termination, decreases) = definition.in_scope(|| {
                    let _variant = tracing::info_span!("logic_fn_variant").entered();
                    self.termination_clauses(
                        local_def_id,
                        generic_args,
                        owner_fn_id,
                        &pred,
                        &arg_sorts,
                        &body,
                    )
                });
                let params: Vec<_> = formula_fn
                    .params()
                    .iter()
                    .map(|ty| type_builder.build(*ty).ty)
                    .collect();
                let ret = type_builder.build(formula_fn.ret()).ty;
                let (checks, definition, elem_law) = definition.in_scope(|| {
                    self.checked_logic_fn_body(local_def_id, &pred, &params, &ret, body)
                });
                self.logic_fn_checks(local_def_id, || {
                    let mut system = self.system.borrow_mut();
                    for clause in termination.into_iter().chain(checks) {
                        system.push_clause(clause);
                    }
                });
                let mut system = self.system.borrow_mut();
                let facts = self.logic_fn_result_facts(&mut system, &pred, &arg_sorts, &ret);
                let facts = match (facts, elem_law) {
                    (Some(facts), Some(law)) => Some(facts.and(law)),
                    (facts, law) => facts.or(law),
                };
                system.push_fn_define_term(
                    pred.clone(),
                    arg_sorts,
                    ret.to_sort(),
                    definition,
                    decreases,
                );
                if let Some(facts) = facts {
                    system.set_result_facts(&pred, facts);
                }
            }
        }
        self.defining_predicates.borrow_mut().pop();
        pred
    }

    /// Refuses to define `def_id` at `generic_args` when the definition is being defined already at
    /// type arguments that these grow from: a predicate or logic function that calls itself at
    /// larger type arguments (`n<T>` calling `n::<Option<T>>`, an impl for `W<T>` calling
    /// `<W<W<T>> as Tr>::a`) would otherwise be defined at ever new instances. Thrust defines one
    /// instance per type arguments, so this polymorphic recursion is refused, as Creusot refuses a
    /// recursive call whose type arguments are not its own, and the message names the chain of
    /// instances, as rustc's "reached the recursion limit while instantiating" does. The growth
    /// shows at the second instance, since the type arguments of a recursive call that grows
    /// contain the caller's. Recursion at smaller type arguments (an impl for `Take<I>` calling
    /// `I`'s, with `I` a `Take<J>`) and other instances of the same definition are not growth.
    ///
    /// Two kinds of terminating recursion are refused as well. Growth that trait dispatch ends
    /// after a few steps (an impl for `Option<T>` calling `T`'s, whose impl for `i64` calls the
    /// one for `Option<Option<i64>>`) is refused at its second instance. A call at an associated
    /// type of the definition's own type argument (`p<T>` calling `p::<T::Out>`) reaches the
    /// definition at the projection, which is not normalized and so contains the earlier
    /// argument; the chain in the message shows the projection.
    fn refuse_growing_instance(&self, def_id: DefId, generic_args: mir_ty::GenericArgsRef<'tcx>) {
        let defining = self.defining_predicates.borrow();
        let Some(start) = defining
            .iter()
            .position(|(id, args, _)| *id == def_id && generic_args_grow_from(generic_args, args))
        else {
            return;
        };
        let chain: Vec<String> = defining[start..]
            .iter()
            .map(|(id, args, _)| self.tcx.def_path_str_with_args(*id, args))
            .chain(std::iter::once(
                self.tcx.def_path_str_with_args(def_id, generic_args),
            ))
            .map(|instance| format!("`{instance}`"))
            .collect();
        self.tcx
            .dcx()
            .struct_span_fatal(
                self.tcx.def_span(def_id),
                "a predicate or logic function calls itself at growing type arguments, which is not supported",
            )
            .with_note(format!(
                "each instance is defined separately: {}",
                chain.join(" calls ")
            ))
            .emit()
    }

    /// The facts of `ret`, the result type of the logic function `pred`, stated of its value at its
    /// parameters: `>= 0` of an unsigned type, and with `THRUST_CHECK_OVERFLOW` its range, but not those
    /// of the elements of sequences (`rty::logic_fn_value_formula`), which hold under a premise
    /// ([`Self::logic_fn_elem_law`]) and join them in an opaque declaration's `:law`. Its
    /// definition has them at every argument ([`Self::checked_logic_fn_body`]), so they hold of
    /// every interpretation an opaque declaration stands for, as the value of an opaque function in
    /// Dafny or Verus keeps the constraint of its result type. `None` when the type states none,
    /// and when stating them needs an existential (the payload of an enum with `THRUST_CHECK_OVERFLOW`):
    /// a law of the form `forall params. exists payload. ..` has no test with PCSat, so that
    /// declaration keeps no law.
    fn logic_fn_result_facts(
        &self,
        system: &mut chc::System,
        pred: &chc::UserDefinedPred,
        arg_sorts: &IndexVec<chc::TermVarIdx, chc::Sort>,
        ret: &rty::Type<rty::Closed>,
    ) -> Option<chc::Formula> {
        let args = arg_sorts.indices().map(chc::Term::var).collect();
        let value = chc::Term::user_defined_fn(pred.clone(), ret.to_sort(), args);
        let (payloads, facts) = rty::logic_fn_value_formula(
            ret,
            value,
            || system.new_user_quantified_var(),
            &self.enum_defs,
        )?;
        payloads.is_empty().then_some(facts)
    }

    /// The definition of the logic function `pred` from its `body`, and the clauses checking that
    /// its value has the facts of its result type `ret` but for those of the elements of sequences
    /// (`rty::logic_fn_value_fact_checks`), which every call's result is assumed to have, while the
    /// body's arithmetic is unbounded; and that it has those of the elements under their premise
    /// ([`Self::logic_fn_elem_law`]), which is returned with them and recorded for the calls of
    /// `pred` ([`Self::logic_fn_call_facts`]) with its result type before the body's are read.
    ///
    /// The definition is total in the facts: where the arguments lack the quantifier-free facts of
    /// the parameters' types (`rty::domain_guard`), its value is a fixed value of `ret` that has
    /// them (`rty::fact_witness`), as a cast in Verus's specifications gives some value of the
    /// type and a Why3 range type has no value outside its range. So a call has the facts at any
    /// arguments, and the check is made where the arguments have those facts. A call in the body
    /// of a logic function defined before or of this one is assumed to have its result type's
    /// facts under the conditions on the way to it: for this one, the induction hypothesis, which
    /// the variant the termination clauses check makes well-founded.
    fn checked_logic_fn_body(
        &self,
        local_def_id: LocalDefId,
        pred: &chc::UserDefinedPred,
        params: &[rty::Type<rty::Closed>],
        ret: &rty::Type<rty::Closed>,
        body: chc::Term,
    ) -> (Vec<chc::Clause>, chc::Term, Option<chc::Formula>) {
        use rty::ClauseBuilderExt as _;
        let span = self.tcx.def_span(local_def_id);
        let checks = rty::logic_fn_value_fact_checks(ret, &self.enum_defs).unwrap_or_else(|ty| {
            self.tcx.dcx().span_fatal(
                span,
                format!(
                    "a logic function of result type {}: the ranges of the integers a recursive \
                     enum holds cannot be checked",
                    ty.display()
                ),
            )
        });
        let guard = params
            .iter()
            .enumerate()
            .filter_map(|(i, param)| {
                rty::domain_guard(param, chc::Term::var(chc::TermVarIdx::from_usize(i)))
            })
            .reduce(chc::Term::and);
        // The definition is made total in the facts outside the elements of sequences only.
        let total_guard = guard.as_ref().filter(|_| !checks.is_top());
        let premise_guard = guard.as_ref().filter(|_| checks.is_top());
        let elem_law = self.logic_fn_elem_law(pred, params, ret, premise_guard);
        let elem_checks = rty::logic_fn_elem_facts(ret, &self.enum_defs);
        self.logic_fn_results.borrow_mut().insert(
            pred.clone(),
            LogicFnResult {
                ret: ret.clone(),
                elem_law: elem_law.clone(),
            },
        );
        if checks.is_top() && elem_checks.is_top() {
            return (Vec::new(), body, elem_law);
        }
        let param_idx = rty::FunctionParamIdx::from_usize;
        let free = |term: &chc::Term| {
            term.clone()
                .map_var(|v| rty::RefinedTypeVar::Free(param_idx(v.index())))
        };

        let mut builder = chc::ClauseBuilder::default();
        for (i, param) in params.iter().enumerate() {
            let sort = param.to_sort();
            let var = builder.add_mapped_var(param_idx(i), sort.clone());
            builder.add_environment_origin(
                chc::debug::origin::Entry::parameter(param_idx(i), &sort)
                    .var_mapping(param_idx(i), var),
            );
        }
        if let Some(guard) = &guard {
            let in_domain = chc::Formula::Atom(free(guard).equal_to(chc::Term::bool(true)));
            builder.add_refinement(rty::Refinement::<rty::FunctionParamIdx>::from(in_domain));
        }
        for hypothesis in self.logic_fn_call_facts(&body) {
            builder.add_refinement(hypothesis.map_free_var(|v| param_idx(v.index())));
        }
        let value = rty::Refinement::<rty::FunctionParamIdx>::from(
            chc::Term::var(rty::RefinedTypeVar::Value).equal_to(free(&body)),
        );
        let mut clauses = Vec::new();
        if !checks.is_top() {
            let mut builder = builder.clone();
            let checks = checks.map_free_var(|v| match v {});
            clauses = rty::fact_check_clauses(&mut builder, ret, value.clone(), checks);
        }
        if !elem_checks.is_top() {
            // The premise: the facts of the elements of the arguments' sequences.
            for (i, param) in params.iter().enumerate() {
                let arg = chc::Term::var(rty::RefinedTypeVar::Free(param_idx(i)));
                if let Some(premise) = rty::logic_fn_elem_formula(param, arg, &self.enum_defs) {
                    builder.add_refinement(rty::Refinement::<rty::FunctionParamIdx>::from(premise));
                }
            }
            clauses.extend(rty::fact_check_clauses(
                &mut builder,
                ret,
                value,
                elem_checks.map_free_var(|v| match v {}),
            ));
        }

        let definition = match total_guard {
            Some(guard) => self.totalized_logic_fn(span, ret, guard.clone(), body),
            None => body,
        };
        (clauses, definition, elem_law)
    }

    /// The facts of the elements of the sequences the value of the logic function `pred` holds
    /// (`rty::logic_fn_elem_facts` of its result type `ret`) under the premise that its arguments
    /// have those of their parameters' types `params`, as a formula over its parameters; `None`
    /// when `ret` states none. The premise is that of a Creusot logic function whose `requires` is
    /// the premise and whose `ensures` is the conclusion: its axiom states the `ensures` where the
    /// `requires` holds. An argument whose elements lack the facts, such as a value a quantifier
    /// binds without `THRUST_CHECK_OVERFLOW`, may give a value whose elements lack them (an identity
    /// function), so the facts are not stated of every value, unlike those outside sequences
    /// (`rty::logic_fn_value_facts`). Where `guard`, the domain of the definition, does not make
    /// it total ([`Self::checked_logic_fn_body`]), the premise includes it, since the body is
    /// checked inside it only; elsewhere a value outside the domain has the facts.
    fn logic_fn_elem_law(
        &self,
        pred: &chc::UserDefinedPred,
        params: &[rty::Type<rty::Closed>],
        ret: &rty::Type<rty::Closed>,
        guard: Option<&chc::Term>,
    ) -> Option<chc::Formula> {
        let arg = |i: usize| chc::Term::var(chc::TermVarIdx::from_usize(i));
        let args = (0..params.len()).map(arg).collect();
        let value = chc::Term::user_defined_fn(pred.clone(), ret.to_sort(), args);
        let conclusion = rty::logic_fn_elem_formula(ret, value, &self.enum_defs)?;
        let premise = params
            .iter()
            .enumerate()
            .filter_map(|(i, param)| rty::logic_fn_elem_formula(param, arg(i), &self.enum_defs))
            .chain(
                guard
                    .map(|guard| chc::Formula::Atom(guard.clone().equal_to(chc::Term::bool(true)))),
            )
            .reduce(chc::Formula::and);
        Some(match premise {
            Some(premise) => premise.implies(conclusion),
            None => conclusion,
        })
    }

    /// `ite(guard, body, w)`: the logic function of `body`, at arguments outside its domain `guard`
    /// a value `w` of its result type `ret` that has the type's facts (`rty::fact_witness`).
    fn totalized_logic_fn(
        &self,
        span: rustc_span::Span,
        ret: &rty::Type<rty::Closed>,
        guard: chc::Term,
        body: chc::Term,
    ) -> chc::Term {
        let witness = rty::fact_witness(ret, body.clone(), &self.enum_defs).unwrap_or_else(|| {
            self.tcx.dcx().span_fatal(
                span,
                format!(
                    "a logic function of result type {}: no value of a part of it with facts can be \
                     built",
                    ret.display()
                ),
            )
        });
        chc::Term::ite(guard, body, witness)
    }

    /// The facts of the result type of each call in `body` to a logic function defined so far,
    /// those of the elements of its sequences under their premise ([`Self::logic_fn_elem_law`]),
    /// under the `ite` conditions on the way to it.
    fn logic_fn_call_facts(&self, body: &chc::Term) -> Vec<rty::Refinement<chc::TermVarIdx>> {
        let results = self.logic_fn_results.borrow();
        body.guarded_calls()
            .into_iter()
            .filter_map(|call| {
                let LogicFnResult { ret, elem_law } = results.get(&call.callee)?;
                let args: Vec<_> = call
                    .args
                    .iter()
                    .map(|arg| arg.clone().map_var(rty::RefinedTypeVar::Free))
                    .collect();
                let result = chc::Term::user_defined_fn(call.callee, call.sort, call.args)
                    .map_var(rty::RefinedTypeVar::Free);
                let conditions = call
                    .guards
                    .into_iter()
                    .map(|guard| {
                        chc::Formula::Atom(
                            guard
                                .map_var(rty::RefinedTypeVar::Free)
                                .equal_to(chc::Term::bool(true)),
                        )
                    })
                    .fold(chc::Formula::top(), chc::Formula::and);
                let mut facts = rty::logic_fn_value_facts(ret, &self.enum_defs)
                    .map_free_var(|v| match v {})
                    .subst_value_var(|| result.clone());
                if let Some(law) = elem_law {
                    let law = law.clone().subst_var(|i| args[i.index()].clone());
                    facts.push_conj(rty::Refinement::from(law));
                }
                Some(facts.guarded(conditions))
            })
            .collect()
    }

    /// The clauses requiring the variant of the logic function `local_def_id` to be
    /// non-negative and to decrease at each call `body` makes to `pred`, its own instance, under
    /// the conditions on the way to the call, and the variant if there is such a call. A `define-fun-rec` that does not terminate could
    /// make the query inconsistent, so the variant is translated while the function is being
    /// defined: a variant that calls it could otherwise be discharged by that inconsistency.
    fn termination_clauses(
        &self,
        local_def_id: LocalDefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        owner_fn_id: DefId,
        pred: &chc::UserDefinedPred,
        arg_sorts: &IndexVec<chc::TermVarIdx, chc::Sort>,
        body: &chc::Term,
    ) -> (Vec<chc::Clause>, Option<chc::Term>) {
        if body.calls_under_lambda(pred) {
            unimplemented!("a recursive call under a lambda: {pred}");
        }
        let calls: Vec<_> = body
            .guarded_calls()
            .into_iter()
            .filter(|call| &call.callee == pred)
            .collect();
        if calls.is_empty() {
            return (Vec::new(), None);
        }
        let (variant_def_id, path_args) = self
            .extract_path_and_args_with_attr(local_def_id, &analyze::annot::variant_path_path())
            .expect("a recursive logic function has a variant");
        let variant_args = self.marker_path_args(local_def_id, path_args, generic_args);
        use mir_ty::TypeVisitableExt as _;
        self.defining_predicates.borrow_mut().push((
            variant_def_id,
            variant_args,
            variant_args.has_param().then_some(owner_fn_id),
        ));
        let variant_fn = self
            .formula_fn_with_args(variant_def_id.expect_local(), variant_args, owner_fn_id)
            .expect("a variant is a formula function");
        self.defining_predicates.borrow_mut().pop();
        let annot_fn::FormulaFnBody::Term(variant) = variant_fn.body() else {
            panic!("a variant is a term");
        };
        let variant = variant
            .clone()
            .map_var(|idx| chc::TermVarIdx::from(idx.index()));
        let name = self.tcx.def_path_str(local_def_id.to_def_id());

        let clauses = calls
            .into_iter()
            .flat_map(|call| {
                let mut builder = chc::ClauseBuilder::default();
                for (var, sort) in arg_sorts.iter_enumerated() {
                    builder.add_var(sort.clone());
                    builder.add_environment_origin(chc::debug::origin::Entry::parameter(var, sort));
                }
                for guard in call.guards {
                    builder.add_body(
                        guard.equal_to(chc::Term::bool(true)).into(),
                        chc::debug::origin::Entry::described(format!(
                            "a condition on the way to a recursive call of {name}"
                        )),
                    );
                }
                let at_call = variant.clone().subst_var(|v| call.args[v.index()].clone());
                let non_negative = chc::Atom::new(
                    chc::KnownPred::LESS_THAN_OR_EQUAL.into(),
                    vec![chc::Term::int(0), variant.clone()],
                );
                let smaller = chc::Atom::new(
                    chc::KnownPred::LESS_THAN.into(),
                    vec![at_call, variant.clone()],
                );
                let decreases = chc::Formula::Atom(non_negative).and(chc::Formula::Atom(smaller));
                builder.head(
                    decreases.into(),
                    chc::debug::origin::Entry::described(format!(
                        "the variant of {name} decreases at a recursive call"
                    )),
                )
            })
            .collect();
        (clauses, Some(variant))
    }

    /// The symbol and result sort for a call to the `#[thrust_macros::logic]` function `def_id`
    /// at `generic_args`, defined like a predicate instance.
    pub fn logic_fn_with_args(
        &self,
        def_id: DefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        owner_fn_id: DefId,
    ) -> (chc::UserDefinedPred, chc::Sort) {
        let symbol = self.predicate_with_args(def_id, generic_args, owner_fn_id);
        let fn_sig = self.tcx.fn_sig(def_id);
        let ret = if generic_args.is_empty() {
            fn_sig.skip_binder()
        } else {
            fn_sig.instantiate(self.tcx, generic_args)
        }
        .skip_binder()
        .output();
        let ret_sort = self
            .type_builder(self.def_ids(), owner_fn_id)
            .build(ret)
            .to_sort();
        (symbol, ret_sort)
    }

    pub fn formula_fn_with_args(
        &self,
        local_def_id: LocalDefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        owner_fn_id: DefId,
    ) -> Option<annot_fn::FormulaFn<'tcx>> {
        self.formula_fn_translated(local_def_id, generic_args, owner_fn_id, None)
    }

    /// The formula function of the `requires` or `ensures` of `contract_of` (`attr_path` is its
    /// marker), with `contract_of` at `generic_args`. It may name the const parameters of the
    /// function it is the contract of ([`ghost_const`]).
    fn contract_formula_fn_with_args(
        &self,
        contract_of: LocalDefId,
        attr_path: &[Symbol],
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        owner_fn_id: DefId,
    ) -> Option<(DefId, annot_fn::FormulaFn<'tcx>)> {
        let (formula_def_id, path_args) =
            self.extract_path_and_args_with_attr(contract_of, attr_path)?;
        let Some(formula_local) = formula_def_id.as_local() else {
            panic!("a contract is expected to refer to a local def, but found: {formula_def_id:?}");
        };
        let formula_fn = self
            .formula_fn_translated(
                formula_local,
                self.marker_path_args(contract_of, path_args, generic_args),
                owner_fn_id,
                Some((contract_of.to_def_id(), path_args)),
            )
            .unwrap_or_else(|| panic!("the contract {formula_def_id:?} is not a formula function"));
        Some((formula_def_id, formula_fn))
    }

    /// The generic arguments of the function a marker path in the body of `local_def_id` names,
    /// with `local_def_id` at `generic_args`: `path_args`, which the path is written with, are
    /// over the generics of `local_def_id`. The two functions' generics do not agree by position
    /// even where the macros give them the same list: whether a lifetime is among them depends on
    /// where the signature names it (rustc's late-bound lifetimes).
    pub fn marker_path_args(
        &self,
        local_def_id: LocalDefId,
        path_args: mir_ty::GenericArgsRef<'tcx>,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
    ) -> mir_ty::GenericArgsRef<'tcx> {
        if self.tcx.is_closure_like(local_def_id.to_def_id()) {
            return self.closure_spec_args(path_args, local_def_id.to_def_id(), generic_args);
        }
        mir_ty::EarlyBinder::bind(path_args).instantiate(self.tcx, generic_args)
    }

    fn formula_fn_translated(
        &self,
        local_def_id: LocalDefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        owner_fn_id: DefId,
        contract_of: Option<(DefId, mir_ty::GenericArgsRef<'tcx>)>,
    ) -> Option<annot_fn::FormulaFn<'tcx>> {
        let deferred_formula_fn = self.formula_fns.get(&local_def_id)?;

        let key = InstantiationKey {
            generic_args,
            caller_def_id: owner_fn_id,
            contract_of: contract_of.map(|(def_id, _)| def_id),
        };
        let deferred_formula_fn_cache = Rc::clone(&deferred_formula_fn.cache);
        if let Some(formula_fn) = deferred_formula_fn_cache.borrow().get(&key) {
            return Some(formula_fn.clone());
        }

        let mut translator =
            annot_fn::AnnotFnTranslator::new(self, local_def_id, generic_args, owner_fn_id)
                .with_def_id_cache(self.def_ids());
        if let Some((contract_of, path_args)) = contract_of {
            translator = translator.for_contract(contract_of, path_args);
        }
        let formula_fn = translator.into_formula_fn();
        deferred_formula_fn_cache
            .borrow_mut()
            .insert(key, formula_fn.clone());

        tracing::info!(?local_def_id, formula_fn = %formula_fn.display(), ?generic_args, "formula_fn_with_args");
        Some(formula_fn)
    }

    fn instantiate_generic_args(
        ty: &mut rty::RefinedType,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        type_builder: &TypeBuilder<'tcx>,
    ) {
        ty.instantiate_ty_params(
            generic_args
                .types()
                .map(|ty| type_builder.build(ty))
                .collect(),
        );
    }

    pub fn def_ty_with_args(
        &mut self,
        def_id: DefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        caller_def_id: DefId,
    ) -> Option<rty::RefinedType> {
        self.def_ty_at(def_id, generic_args, caller_def_id, DefUse::Call)
    }

    /// The type of `def_id` at `generic_args`, as [`Analyzer::def_ty_with_args`] gives it, for a
    /// call that runs its body there: a trait method's default body as well as any other.
    pub fn running_def_ty_with_args(
        &mut self,
        def_id: DefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        caller_def_id: DefId,
    ) -> Option<rty::RefinedType> {
        self.def_ty_at(def_id, generic_args, caller_def_id, DefUse::Run)
    }

    /// The contract of `def_id` at `generic_args`, as [`Analyzer::def_ty_with_args`] gives it,
    /// without analyzing its body there: for a law whose proof the caller analyzes itself.
    pub fn contract_with_args(
        &mut self,
        def_id: DefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        caller_def_id: DefId,
    ) -> Option<rty::RefinedType> {
        self.def_ty_at(def_id, generic_args, caller_def_id, DefUse::Contract)
    }

    /// Stops at a call of the impl method `local_def_id`, whose body is not analyzed, at arguments
    /// where it has no contract: it writes none, and the std contract of the trait method it
    /// implements covers its type parameters under an assumption (`W<A>: ModelEq`) that fails
    /// there. Nothing would define the type the call takes.
    fn stop_without_contract(
        &self,
        local_def_id: LocalDefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        caller_def_id: DefId,
    ) {
        let def_id = local_def_id.to_def_id();
        // The contract it writes, which a call takes, or none of a trait's: a trusted function that
        // writes none is refused where it is registered.
        if self.contract_written(local_def_id) {
            return;
        }
        let Some(trait_args) = trait_item_args(self.tcx, def_id, generic_args, caller_def_id)
        else {
            return;
        };
        let Some(trait_item) = self.tcx.associated_item(def_id).trait_item_def_id else {
            return;
        };
        if !matches!(self.defs.get(&trait_item), Some(DefTy::Deferred(_)))
            || self
                .covering_spec(trait_item, trait_args, caller_def_id)
                .is_some()
        {
            return;
        }
        self.tcx.dcx().fatal(format!(
            "`{}` calls `{}`, whose body is not analyzed (it is trusted, or outside \
             `THRUST_VERIFY_ONLY`), and the contract of `{}` does not cover it there: without \
             `#[thrust::trusted]` the body is analyzed at the call",
            self.tcx.def_path_str(caller_def_id),
            self.tcx.def_path_str_with_args(def_id, generic_args),
            self.tcx.def_path_str(trait_item),
        ));
    }

    fn def_ty_at(
        &mut self,
        def_id: DefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        caller_def_id: DefId,
        def_use: DefUse,
    ) -> Option<rty::RefinedType> {
        let may_analyze = def_use != DefUse::Contract;
        if !self.per_instance_law_impls.is_empty() && self.is_trait_law(def_id) {
            self.law_uses.borrow_mut().push((def_id, generic_args));
        }
        let type_builder = self.type_builder(self.def_ids(), caller_def_id);
        // The call's arguments, in the target's parameter space; a spec's are bound below.
        let call_args = generic_args;

        let is_generic = matches!(self.defs.get(&def_id)?, DefTy::Generic(_));
        // `generic_args` keys the instance; `spec_args` are the arguments the def carrying the
        // contract is read at (a generic def's extern spec binds the call's by its tail call).
        let (local_def_id, instantiated_ty_cache, deferred_ty_mode, generic_args, spec_args) =
            match self.defs.get(&def_id)? {
                DefTy::Concrete(rty, _) => {
                    let mut def_ty = rty.clone();
                    Self::instantiate_generic_args(&mut def_ty, generic_args, &type_builder);
                    return Some(def_ty);
                }
                DefTy::Generic(generic) => (
                    generic.local_def_id,
                    Rc::clone(&generic.cache),
                    Some(DeferredDefMode::Analyze).filter(|_| {
                        use mir_ty::TypeVisitableExt as _;
                        if !generic_args.types().any(|ty| ty.has_param()) {
                            return true;
                        }
                        // The type arguments are the caller's own type parameters, so
                        // the contract minted just below lives on the caller's abstract
                        // sorts while the placeholder analysis constrains one on the
                        // callee's. Analyzing the body here, under the caller as its
                        // owner, is what puts a defining clause under that contract;
                        // without it the contract is free and the caller is vacuous
                        // from this call onwards.
                        //
                        // Two shapes are kept out:
                        // - a call that lands back on the def whose analysis we are
                        //   inside, which would re-enter that same analysis instance;
                        // - a def whose contract comes from a separate spec function,
                        //   whose body is analyzed under its own owner and so would be
                        //   typed over sorts the call site does not share.
                        def_id != caller_def_id && generic.local_def_id.to_def_id() == def_id
                    }),
                    generic_args,
                    generic.spec_args(self.tcx, generic_args),
                ),
                DefTy::Deferred(specs) => {
                    let (spec, generic_args) = specs.iter().find_map(|spec| {
                        Some((
                            spec,
                            self.spec_args(spec, def_id, generic_args, caller_def_id)?,
                        ))
                    })?;
                    (
                        spec.local_def_id,
                        Rc::clone(&spec.cache),
                        Some(spec.mode),
                        generic_args,
                        generic_args,
                    )
                }
            };

        let key = InstantiationKey {
            generic_args,
            caller_def_id,
            contract_of: None,
        };
        let body_unanalyzed = !deferred_ty_mode.is_some_and(|mode| mode.should_analyze())
            || (is_generic && !self.per_instance_too.contains(&def_id));
        if def_use.runs_body(self.tcx, def_id) && body_unanalyzed {
            self.stop_promised_invariant(def_id, call_args, local_def_id, spec_args, caller_def_id);
        }
        if let Some(rty) = instantiated_ty_cache.borrow().get(&key) {
            return Some(rty.clone());
        }
        let is_own_contract = local_def_id.to_def_id() == def_id;
        if is_own_contract && deferred_ty_mode.is_some_and(|mode| !mode.should_analyze()) {
            self.stop_without_contract(local_def_id, call_args, caller_def_id);
        }

        let expected = {
            let mut analyzer = self.local_def_analyzer(local_def_id);
            analyzer.owner_fn_id(caller_def_id).generic_args(spec_args);
            analyzer.expected_ty()
        };
        instantiated_ty_cache
            .borrow_mut()
            .insert(key, expected.clone());
        tracing::info!(?def_id, rty = %expected.display(), ?generic_args, "deferred def");

        // A generic def's body has been checked once over forall sorts against this contract.
        // Analyzing it again at the instance is needed to define the unknowns minted in
        // `expected` just above (an unannotated or partly annotated contract, or a closure's
        // unknown contract, possibly reached through a predicate's definition), and when the
        // instance is not faithful to the generic check: an `FnMut` closure among the type
        // arguments, whose by-value receiver the instantiated `pre!` reads at a final state equal
        // to the current one; when the contract at the instance is a trait method's spec that
        // does not cover the def's own type parameters, which the generic check did not use
        // (`Iterator::sum`'s at `S = usize`); and when a value of the body has another `Model`
        // there (`is_checked_at_instance`). An `FnMut`-bounded def whose contract does not
        // relate the closure's states by `hist_inv!` is analyzed at every instance, whatever its
        // type arguments (a function item, an `Fn` closure, a type parameter of the caller): its
        // generic analysis is emitted only while no concrete instance has analyzed its body
        // (D34), so an instance that used its contract as instantiated would rely on an analysis
        // that may never be emitted. Otherwise the contract is used as instantiated.
        let fn_mut_bounded = !fn_mut_bounded_params(self.tcx, def_id).is_empty();
        let other_contract = may_analyze
            && is_generic
            && self.is_checked_at_instance(def_id, generic_args, caller_def_id);
        let may_analyze_body =
            may_analyze && deferred_ty_mode.is_some_and(|mode| mode.should_analyze());
        if other_contract && !may_analyze_body {
            let other = if self.takes_narrower_trait_spec(def_id, generic_args, caller_def_id) {
                "takes there a spec of the trait method that does not cover its own type \
                 parameters; its body cannot be checked against that spec"
            } else {
                "has there a value of a type with another `Model` than over its own type \
                 parameters; its body cannot be checked at that model"
            };
            self.tcx.dcx().fatal(format!(
                "`{}` calls `{}`, which {other} inside its own analysis, which is not supported",
                self.tcx.def_path_str(caller_def_id),
                self.tcx.def_path_str_with_args(def_id, generic_args),
            ));
        }
        let analyze_body = may_analyze_body
            && (!is_generic
                || self.per_instance_too.contains(&def_id)
                || self.needs_body_at_instance(
                    def_id,
                    &expected,
                    generic_args,
                    caller_def_id,
                    fn_mut_bounded,
                )
                || other_contract);
        if is_generic && !analyze_body {
            self.reuse_generic_contract(def_id, generic_args, caller_def_id);
        }
        if is_generic && deferred_ty_mode.is_some() {
            tracing::info!(
                ?def_id,
                ?generic_args,
                analyze_body,
                "generic def at an instance"
            );
        }
        if analyze_body && fn_mut_bounded {
            // A chain of nested instances of the same def whose type depth keeps growing stands
            // for polymorphic recursion, which would instantiate the def at ever larger types. A
            // call at a fixed other type (`g(inc, ..)`) reaches an instance already in analysis
            // after a step or two, so its chain stops growing.
            let depth = |args: mir_ty::GenericArgsRef<'tcx>| {
                args.iter().map(extern_spec::type_depth).max().unwrap_or(0)
            };
            let mut growing = 1;
            let mut shallowest = depth(generic_args);
            for (analyzed, args) in self.fn_mut_instances_in_analysis.borrow().iter().rev() {
                if *analyzed != def_id {
                    continue;
                }
                if depth(args) >= shallowest {
                    break;
                }
                growing += 1;
                shallowest = depth(args);
            }
            let recursive = growing > MAX_GROWING_FN_MUT_INSTANCES;
            if recursive {
                self.tcx.dcx().fatal(format!(
                    "`{}` is analyzed at an instance whose body calls it at other type arguments, \
                     as a polymorphically recursive function does, which is not supported",
                    self.tcx.def_path_str(def_id),
                ));
            }
        }
        if analyze_body {
            if fn_mut_bounded {
                self.fn_mut_instances_in_analysis
                    .borrow_mut()
                    .push((def_id, generic_args));
            }
            // The arguments the body is instantiated at: the spec's own body at the bound
            // arguments, a target's body at the call's.
            let body_args = if local_def_id.to_def_id() == def_id {
                generic_args
            } else {
                call_args
            };
            let mut body_analyzer = if local_def_id.to_def_id() == def_id {
                let mut body_analyzer = self.local_def_analyzer(local_def_id);
                body_analyzer
                    .owner_fn_id(caller_def_id)
                    .generic_args(generic_args);
                body_analyzer
            } else {
                let body_local_def_id = def_id
                    .as_local()
                    .expect("Analyze mode is only set for deferred defs keyed on a local def");
                // The body is checked against `expected`, which was built under the caller
                // as its owner; analyzing it under the same owner keeps the contracts it reads
                // (a closure argument's, minted while building `expected`) the same instances.
                // The body is the target's, so it is instantiated at the call's arguments, not at
                // the spec's.
                let mut body_analyzer = self.local_def_analyzer(body_local_def_id);
                body_analyzer
                    .owner_fn_id(caller_def_id)
                    .generic_args(body_args);
                body_analyzer
            };
            let body_local_def_id = body_analyzer.local_def_id();
            body_analyzer.run(&expected);
            if fn_mut_bounded {
                self.fn_mut_instances_in_analysis.borrow_mut().pop();
            }
            use mir_ty::TypeVisitableExt as _;
            if !body_args.has_param() {
                self.concrete_instances
                    .borrow_mut()
                    .insert(body_local_def_id);
                self.analyzed_instances
                    .borrow_mut()
                    .push((body_local_def_id.to_def_id(), body_args));
            }
        }
        Some(expected)
    }

    /// Whether the body of `local_def_id` has been analyzed at type arguments that mention no
    /// type parameter, i.e. once per concrete instantiation reached from a call site.
    ///
    /// Every call at concrete type arguments re-analyzes the callee's body for those arguments
    /// (see [`Analyzer::def_ty_with_args`]), so such an instance checks the body against the
    /// contract instantiated at the call site, including the concrete closure contract of an
    /// `FnMut`-bounded type parameter.
    pub fn has_concrete_instance(&self, local_def_id: LocalDefId) -> bool {
        self.concrete_instances.borrow().contains(&local_def_id)
    }

    /// Whether the instance of the generic `def_id` at `generic_args` is analyzed at its own
    /// type arguments rather than using `expected`, its contract as instantiated. An instance at
    /// an `FnMut` closure, or of an `FnMut`-bounded def, is not when it reuses the generic
    /// analysis ([`Analyzer::reuse_fn_mut_generic`]), which allows unknowns of the closures'
    /// inferred contracts; any other instance is when its contract may name an unknown.
    fn needs_body_at_instance(
        &mut self,
        def_id: DefId,
        expected: &rty::RefinedType,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        caller_def_id: DefId,
        fn_mut_bounded: bool,
    ) -> bool {
        if has_fn_mut_closure(generic_args) || fn_mut_bounded {
            return !self.reuse_fn_mut_generic(def_id, expected, generic_args, caller_def_id);
        }
        self.may_have_pred_var(expected, generic_args, caller_def_id)
    }

    /// Whether a refinement in `rty`, a contract at `generic_args` made from `caller_def_id`,
    /// may name a predicate variable: directly, through the definition of a user-defined
    /// predicate it calls, or through a predicate instance not defined yet. Such an instance's
    /// body can name a predicate variable only through the contract of a closure among
    /// `generic_args`, so it is taken to have one when such a contract does or is not known.
    fn may_have_pred_var(
        &self,
        rty: &rty::RefinedType,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        caller_def_id: DefId,
    ) -> bool {
        self.may_have_pred_var_except(rty, generic_args, caller_def_id, &HashSet::new())
    }

    /// [`Analyzer::may_have_pred_var`], with the predicate variables in `defined_elsewhere` not
    /// counted.
    fn may_have_pred_var_except(
        &self,
        rty: &rty::RefinedType,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        caller_def_id: DefId,
        defined_elsewhere: &HashSet<chc::PredVarId>,
    ) -> bool {
        let reach = self.pred_var_reach_except(rty, defined_elsewhere);
        if reach.found {
            return true;
        }
        if !reach.undefined {
            return false;
        }
        generic_args.types().any(|ty| {
            ty.walk().any(|arg| {
                let Some(mir_ty::TyKind::Closure(closure_def_id, closure_args)) =
                    arg.as_type().map(|ty| ty.kind())
                else {
                    return false;
                };
                let Some(fn_ty) = self.known_function_ty_with_args(
                    *closure_def_id,
                    self.tcx.mk_args(closure_args.as_closure().parent_args()),
                    caller_def_id,
                ) else {
                    return true;
                };
                let reach = self.pred_var_reach_except(
                    &rty::RefinedType::<rty::Closed>::unrefined(fn_ty.into()),
                    defined_elsewhere,
                );
                reach.found || reach.undefined
            })
        })
    }

    fn pred_var_reach<FV>(&self, rty: &rty::RefinedType<FV>) -> chc::PredVarReach {
        self.pred_var_reach_except(rty, &HashSet::new())
    }

    /// [`Analyzer::pred_var_reach`], with the predicate variables in `defined_elsewhere` not
    /// counted.
    fn pred_var_reach_except<FV>(
        &self,
        rty: &rty::RefinedType<FV>,
        defined_elsewhere: &HashSet<chc::PredVarId>,
    ) -> chc::PredVarReach {
        let system = self.system.borrow();
        let mut reach = chc::PredVarReach::default();
        rty.any_pred(&mut |pred| {
            match pred {
                chc::Pred::Var(id)
                    if !system.is_self_defined(*id) && !defined_elsewhere.contains(id) =>
                {
                    reach.found = true
                }
                chc::Pred::UserDefined(p) => {
                    reach.join(system.pred_var_reach_of_except(p, defined_elsewhere))
                }
                _ => {}
            }
            reach.found
        });
        reach
    }

    /// Whether the trait method `def_id` of a local trait has a contract that holds at every
    /// type: written on the method, or an extern spec generic over `Self`. A lookup of it at type
    /// parameters always finds it, so a miss is a defect of Thrust. A method specified only at
    /// some type arguments (a `std.rs` spec of `Iterator::sum` at `usize`) has no such contract:
    /// at a type parameter it is unspecified. The check covers local traits only: the methods of
    /// another crate's trait register as `Deferred` specs, unless `trusted_derive` registers them
    /// as generic.
    pub fn trait_contract_promised(&self, def_id: DefId) -> bool {
        self.trait_method_contract_written(def_id)
            && matches!(self.defs.get(&def_id), Some(DefTy::Generic(_)))
    }

    /// Aborts on a lookup that missed the contract of `def_id` at type parameters though
    /// [`Self::trait_contract_promised`] holds: a generic def's lookup does not miss.
    pub fn bug_missed_trait_contract(&self, span: rustc_span::Span, def_id: DefId) -> ! {
        self.tcx.dcx().span_bug(
            span,
            format!(
                "the contract of the trait method `{}`, which holds at every type, was not found \
                 at its type parameters",
                self.tcx.def_path_str(def_id)
            ),
        )
    }

    /// [`TypeBuilder::build_unspecified_method_type`] for a call or a `pre!`, which take the
    /// method to accept any arguments: that is recorded for the caller
    /// ([`Self::record_assumed_total_method`]) and checked at each instance. The type's result is
    /// constrained by its post predicate, which nothing defines at a type parameter. A `post!`
    /// takes the type from `build_unspecified_method_type` without the record.
    pub fn unspecified_trait_method_ty_assumed_total(
        &self,
        type_builder: &TypeBuilder<'tcx>,
        def_id: DefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
    ) -> rty::FunctionType {
        self.record_assumed_total_method(type_builder.owner_fn_id(), def_id, generic_args);
        type_builder.build_unspecified_method_type(def_id, generic_args)
    }

    /// Whether `local_def_id` is a predicate or logic function with a Rust body.
    pub fn is_formula_fn(&self, local_def_id: LocalDefId) -> bool {
        self.formula_fns.contains_key(&local_def_id)
    }

    pub fn register_formula_fn(&mut self, local_def_id: LocalDefId) {
        tracing::info!(?local_def_id, "register_formula_fn");
        self.formula_fns.insert(
            local_def_id,
            DeferredFormulaFnDef {
                cache: Rc::new(RefCell::new(HashMap::new())),
            },
        );
    }

    pub fn register_basic_block_ty_with_precondition(
        &mut self,
        key: AnalysisKey<'tcx>,
        bb: BasicBlock,
        rty: BasicBlockType,
    ) {
        self.register_basic_block_def(
            key,
            bb,
            BasicBlockDef {
                ty: rty,
                has_precondition: true,
                has_param_types: bb == rustc_middle::mir::START_BLOCK,
            },
        );
    }

    pub fn register_basic_block_ty_without_precondition(
        &mut self,
        key: AnalysisKey<'tcx>,
        bb: BasicBlock,
        rty: BasicBlockType,
    ) {
        self.register_basic_block_def(
            key,
            bb,
            BasicBlockDef {
                ty: rty,
                has_precondition: false,
                has_param_types: false,
            },
        );
    }

    fn register_basic_block_def(
        &mut self,
        key: AnalysisKey<'tcx>,
        bb: BasicBlock,
        def: BasicBlockDef,
    ) {
        tracing::debug!(
            def_id = ?key.local_def_id,
            ?bb,
            rty = %def.ty.display(),
            has_precondition = def.has_precondition,
            "register_basic_block_def",
        );
        self.basic_blocks.entry(key).or_default().insert(bb, def);
    }

    pub fn basic_block_ty(&self, key: AnalysisKey<'tcx>, bb: BasicBlock) -> &BasicBlockType {
        &self.basic_blocks[&key][&bb].ty
    }

    pub fn basic_block_has_param_types(&self, key: AnalysisKey<'tcx>, bb: BasicBlock) -> bool {
        self.basic_blocks[&key][&bb].has_param_types
    }

    pub fn inherit_basic_block_param_types(
        &mut self,
        key: AnalysisKey<'tcx>,
        bb: BasicBlock,
        types: IndexVec<rty::FunctionParamIdx, rty::Type<rty::FunctionParamIdx>>,
    ) {
        let def = self
            .basic_blocks
            .get_mut(&key)
            .unwrap()
            .get_mut(&bb)
            .unwrap();
        if def.has_param_types {
            return;
        }
        for (idx, ty) in types.into_iter_enumerated() {
            def.ty.set_param_type(idx, ty);
        }
        def.has_param_types = true;
    }

    pub fn basic_block_ty_with_precondition(
        &self,
        key: AnalysisKey<'tcx>,
        bb: BasicBlock,
    ) -> &BasicBlockType {
        let def = &self.basic_blocks[&key][&bb];
        assert!(
            def.has_precondition,
            "basic block does not have precondition"
        );
        &def.ty
    }

    pub fn register_well_known_defs(&mut self) {
        let panic_ty = {
            let param = rty::RefinedType::new(
                rty::PointerType::immut_to(rty::Type::string()).into(),
                rty::Refinement::bottom(),
            );
            let ret = rty::RefinedType::new(rty::Type::never(), rty::Refinement::bottom());
            rty::FunctionType::new([param.vacuous()].into_iter().collect(), ret)
        };
        let panic_def_id = self
            .tcx
            .require_lang_item(LangItem::Panic, rustc_span::DUMMY_SP);
        self.register_def(
            panic_def_id,
            rty::RefinedType::unrefined(panic_ty.into()),
            None,
        );
    }

    pub fn new_env(&self) -> Env {
        refine::Env::new(Rc::clone(&self.enum_defs))
    }

    pub fn crate_analyzer(&mut self) -> crate_::Analyzer<'tcx, '_> {
        crate_::Analyzer::new(self)
    }

    pub fn local_def_analyzer(
        &mut self,
        local_def_id: LocalDefId,
    ) -> local_def::Analyzer<'tcx, '_> {
        local_def::Analyzer::new(self, local_def_id)
    }

    pub fn basic_block_analyzer(
        &mut self,
        key: AnalysisKey<'tcx>,
        bb: BasicBlock,
    ) -> basic_block::Analyzer<'tcx, '_> {
        basic_block::Analyzer::new(self, key, bb)
    }

    pub fn type_builder(&self, def_ids: DefIdCache<'tcx>, owner_fn_id: DefId) -> TypeBuilder<'tcx> {
        TypeBuilder::new(
            self.tcx,
            def_ids,
            owner_fn_id,
            self.type_params.clone(),
            self.system.clone(),
            self.enum_defs.clone(),
            self.length_vars.clone(),
        )
    }

    pub fn solve(&mut self) {
        let options = self.pass_options.clone();
        let loop_heads = std::mem::take(&mut self.loop_heads);
        chc::passes::add_candidate_atoms(&mut self.system.borrow_mut(), loop_heads, &options);
        let mut reverse = HashMap::new();
        for (tp, &idx) in self.type_params.borrow().iter() {
            if let TypeParam::GenericType { local_idx, .. } = tp {
                reverse.insert(idx, *local_idx);
            }
        }
        self.system.borrow_mut().type_params_reverse = reverse;
        self.mark_opaque_predicates();
        chc::passes::settle_type_ranges(&mut self.system.borrow_mut());
        self.check_split_goals_attributes();
        let config = crate::report::Config::from_env(self.tcx);
        match options.split_jobs {
            Ok(None) => {}
            Ok(Some(jobs)) => {
                self.solve_parts(jobs, config.as_ref());
                return;
            }
            Err(err) => {
                self.tcx.dcx().err(err);
                return;
            }
        }
        let requests = config
            .as_ref()
            .map(crate::report::Config::requests)
            .unwrap_or_default();
        let answer = self.system.borrow().solve_with(requests, &options);
        let refuted = match &config {
            Some(config) => {
                let system = self.system.borrow();
                self.report(config, &system, std::slice::from_ref(&answer), &[], &[])[0]
            }
            None => crate::report::Refuted::No,
        };
        let Err(err) = answer.result else {
            return;
        };
        let at = match refuted {
            crate::report::Refuted::AsError => return,
            crate::report::Refuted::At(span) => Some(span),
            crate::report::Refuted::No => None,
        };
        self.verification_error(&self.system.borrow(), &err, at)
            .emit();
        self.note_options_saying_more(&[&err], requests.proof, false);
    }

    /// Makes each `#[thrust::opaque]` predicate or logic function opaque in the system
    /// (`chc::System::make_opaque`), and lets the clauses from the body of a function marked
    /// `#[thrust::reveal]` read the definitions of the opaque functions of its module
    /// (`chc::System::reveal_in`), as Dafny's and Verus's `reveal` does in the proof it is
    /// written in. Code that does not reveal one reads it through the contracts and lemmas
    /// stated of it, which are checked where code that reveals it is analyzed.
    fn mark_opaque_predicates(&self) {
        let reveal_scopes = self.check_opacity_attributes();
        let module_of = |def: LocalDefId| self.tcx.parent_module_from_def_id(def).to_local_def_id();
        let mut system = self.system.borrow_mut();
        // Each opaque instance with its item.
        let mut opaque: Vec<(chc::UserDefinedPred, LocalDefId)> = Vec::new();
        for (pred, def) in self.opaque_predicates.borrow().iter() {
            // Universally quantifying a definition strengthens the clauses only when it is closed:
            // one that applies an unknown (a closure's inferred contract) keeps its definition.
            if system.definition_applies_unknown(pred) {
                self.tcx.dcx().span_warn(
                    self.tcx.def_span(*def),
                    "this `#[thrust::opaque]` function keeps its definition here: at this instance it applies a contract left to inference",
                );
                continue;
            }
            system.make_opaque(pred.clone());
            opaque.push((pred.clone(), *def));
        }
        // The clauses of a revealing body read the definitions of the opaque functions its reveal
        // names, or of its module's; a closure's body is its own, but the reveal written on the
        // function it is in covers it, as Dafny's `reveal` covers the lambdas in its scope. The
        // checks of a logic function read those of its own module, as Creusot's `#[open]` and
        // Verus's `closed spec fn` show a definition to the spec functions of their module.
        let revealing_bodies = self
            .body_clauses
            .borrow()
            .iter()
            .filter_map(|(def, range)| {
                let root = self.tcx.typeck_root_def_id(def.to_def_id()).expect_local();
                Some((reveal_scopes.get(&root)?.clone(), range.clone()))
            })
            .collect::<Vec<_>>();
        let logic_fn_checks = self
            .logic_fn_check_clauses
            .borrow()
            .iter()
            .map(|(def, range)| (RevealScope::of_module(module_of(*def)), range.clone()))
            .collect::<Vec<_>>();
        for (scope, range) in revealing_bodies.into_iter().chain(logic_fn_checks) {
            let preds: Vec<chc::UserDefinedPred> = opaque
                .iter()
                .filter(|(_, def)| scope.contains(*def, module_of(*def)))
                .map(|(pred, _)| pred.clone())
                .collect();
            let ids: Vec<chc::ClauseId> = range.map(chc::ClauseId::from_usize).collect();
            system.reveal_in(&ids, &preds);
        }
    }

    /// Starts attributing the clauses pushed from now on to the body of `def`, until
    /// [`Analyzer::exit_body`]; a body analyzed meanwhile (a callee at an instance) takes the
    /// clauses it pushes.
    pub fn enter_body(&self, def: LocalDefId) {
        self.push_stretch(Some(def));
    }

    pub fn exit_body(&self) {
        self.pop_stretch();
    }

    /// Pushes the clauses `push` pushes as the checks of the logic function `def`, outside every
    /// body: they read the definitions of `def`'s module's opaque functions
    /// ([`Analyzer::mark_opaque_predicates`]), whichever body first made an instance of it.
    fn logic_fn_checks(&self, def: LocalDefId, push: impl FnOnce()) {
        self.push_stretch(None);
        let start = self.system.borrow().clauses.len();
        push();
        let end = self.system.borrow().clauses.len();
        self.logic_fn_check_clauses
            .borrow_mut()
            .push((def, start..end));
        self.pop_stretch();
    }

    fn push_stretch(&self, def: Option<LocalDefId>) {
        let now = self.system.borrow().clauses.len();
        let mut stack = self.body_stack.borrow_mut();
        if let Some(&(Some(outer), start)) = stack.last() {
            self.body_clauses.borrow_mut().push((outer, start..now));
        }
        stack.push((def, now));
    }

    fn pop_stretch(&self) {
        let now = self.system.borrow().clauses.len();
        let mut stack = self.body_stack.borrow_mut();
        let (def, start) = stack.pop().expect("a stretch to end");
        if let Some(def) = def {
            self.body_clauses.borrow_mut().push((def, start..now));
        }
        if let Some(outer) = stack.last_mut() {
            outer.1 = now;
        }
    }

    /// Whether `def` is a function whose body Thrust analyzes: not a closure, nor a trusted,
    /// predicate or logic function.
    fn body_is_analyzed(&self, def: LocalDefId) -> bool {
        matches!(
            self.tcx.def_kind(def),
            rustc_hir::def::DefKind::Fn | rustc_hir::def::DefKind::AssocFn
        ) && ![
            analyze::annot::predicate_path(),
            analyze::annot::logic_path(),
        ]
        .iter()
        .any(|path| analyze::annot::has_thrust_attr(self.tcx, def.to_def_id(), path))
            && !is_trusted(self.tcx, def.to_def_id())
    }

    /// Stops at a `#[thrust::split_goals]` on anything but a function whose body Thrust analyzes
    /// (not a closure, which takes the attribute of the function it is written in, nor a predicate,
    /// logic or trusted function): rustc does not check `thrust::` attributes, and it would
    /// otherwise change nothing.
    fn check_split_goals_attributes(&self) {
        let items = self.tcx.hir_crate_items(()).definitions();
        let defs: HashSet<LocalDefId> = items.chain(self.tcx.hir_body_owners()).collect();
        for def in defs {
            if !analyze::annot::has_thrust_attr(
                self.tcx,
                def.to_def_id(),
                &analyze::annot::split_goals_path(),
            ) {
                continue;
            }
            let analyzed = self.body_is_analyzed(def);
            if !analyzed {
                self.tcx.dcx().span_err(
                    self.tcx.def_span(def),
                    "`#[thrust::split_goals]` applies only to a function whose body Thrust analyzes",
                );
            }
        }
    }

    /// Stops at a `#[thrust::opaque]` on anything but a predicate or logic function with a Rust
    /// body, and at a `#[thrust::reveal]` that would reveal nothing: in a module without an opaque
    /// function, or on an item whose body Thrust does not analyze. rustc does not check `thrust::`
    /// attributes, and either would otherwise change nothing.
    fn check_opacity_attributes(&self) -> HashMap<LocalDefId, RevealScope> {
        let opaque_path = analyze::annot::opaque_path();
        let defs: Vec<LocalDefId> = self.tcx.hir_crate_items(()).definitions().collect();
        let mut opaque_modules = HashSet::new();
        for &def in &defs {
            if !analyze::annot::has_thrust_attr(self.tcx, def.to_def_id(), &opaque_path) {
                continue;
            }
            let spec_fn = analyze::annot::has_thrust_attr(
                self.tcx,
                def.to_def_id(),
                &analyze::annot::predicate_path(),
            ) || analyze::annot::has_thrust_attr(
                self.tcx,
                def.to_def_id(),
                &analyze::annot::logic_path(),
            );
            if !spec_fn || !self.formula_fns.contains_key(&def) {
                self.tcx.dcx().span_err(
                    self.tcx.def_span(def),
                    "`#[thrust::opaque]` applies only to a predicate or logic function with a Rust body",
                );
            }
            opaque_modules.insert(self.tcx.parent_module_from_def_id(def).to_local_def_id());
        }
        let mut scopes = HashMap::new();
        for &def in &defs {
            let attrs: Vec<_> = self
                .tcx
                .get_attrs_by_path(def.to_def_id(), &analyze::annot::reveal_path())
                .collect();
            if attrs.is_empty() {
                continue;
            }
            let analyzed = self.body_is_analyzed(def);
            if !analyzed {
                self.tcx.dcx().span_err(
                    self.tcx.def_span(def),
                    "`#[thrust::reveal]` applies only to a function whose body Thrust analyzes",
                );
            }
            let module = self.tcx.parent_module_from_def_id(def).to_local_def_id();
            let mut named = HashSet::new();
            let mut bare = false;
            for attr in attrs {
                match analyze::annot::reveal_paths(attr) {
                    Err(message) => {
                        self.tcx.dcx().span_err(attr.span(), message);
                    }
                    Ok(None) => bare = true,
                    Ok(Some(paths)) => {
                        for path in paths {
                            if let Some(target) =
                                self.reveal_target(def, module, &path, attr.span())
                            {
                                named.insert(target);
                            }
                        }
                    }
                }
            }
            if bare && !opaque_modules.contains(&module) {
                self.tcx.dcx().span_err(
                    self.tcx.def_span(def),
                    "`#[thrust::reveal]` reveals the opaque functions of its module, and this module has none; name the functions to reveal as `#[thrust::reveal(path::to::f)]`",
                );
            }
            let scope = RevealScope {
                module: bare.then_some(module),
                named,
            };
            scopes.insert(def, scope);
        }
        scopes
    }

    /// The opaque function `path` names, resolved from `module` (relative to it, or from `crate`,
    /// `self` or `super`, a function of a module or an associated function of a type's inherent
    /// impl), with an error at `span` if it names none, names a function that is not
    /// `#[thrust::opaque]`, or one not visible from `def`.
    fn reveal_target(
        &self,
        def: LocalDefId,
        module: LocalDefId,
        path: &[Symbol],
        span: rustc_span::Span,
    ) -> Option<LocalDefId> {
        let shown = path
            .iter()
            .map(|s| s.as_str())
            .collect::<Vec<_>>()
            .join("::");
        let Some(target) = self.resolve_path(module, path) else {
            self.tcx
                .dcx()
                .span_err(span, format!("`#[thrust::reveal]`: cannot find `{shown}`"));
            return None;
        };
        let opaque = target.as_local().filter(|t| {
            analyze::annot::has_thrust_attr(self.tcx, t.to_def_id(), &analyze::annot::opaque_path())
        });
        let Some(target) = opaque else {
            self.tcx.dcx().span_err(
                span,
                format!("`#[thrust::reveal]`: `{shown}` is not a `#[thrust::opaque]` function"),
            );
            return None;
        };
        if !self
            .tcx
            .visibility(target.to_def_id())
            .is_accessible_from(def.to_def_id(), self.tcx)
        {
            self.tcx.dcx().span_err(
                span,
                format!("`#[thrust::reveal]`: `{shown}` is not visible here"),
            );
            return None;
        }
        Some(target)
    }

    /// The item `path` names from `module`: its segments walk modules, then at most one type whose
    /// inherent impls hold the last segment.
    fn resolve_path(&self, module: LocalDefId, path: &[Symbol]) -> Option<DefId> {
        use rustc_hir::def::DefKind;
        use rustc_span::symbol::kw;
        let (mut current, mut rest) = (module.to_def_id(), path);
        match rest.first() {
            Some(&kw::Crate) => {
                current = rustc_span::def_id::CRATE_DEF_ID.to_def_id();
                rest = &rest[1..];
            }
            Some(&kw::SelfLower) => rest = &rest[1..],
            _ => {}
        }
        while rest.first() == Some(&kw::Super) {
            current = self.tcx.opt_parent(current)?;
            rest = &rest[1..];
        }
        for (i, name) in rest.iter().enumerate() {
            let last = i + 1 == rest.len();
            current = match self.tcx.def_kind(current) {
                DefKind::Mod => self.module_child(current, *name, last)?,
                DefKind::Struct | DefKind::Enum | DefKind::Union if last => self
                    .tcx
                    .inherent_impls(current)
                    .iter()
                    .flat_map(|imp| self.tcx.associated_item_def_ids(*imp))
                    .copied()
                    .find(|item| self.tcx.item_name(*item) == *name)?,
                _ => return None,
            };
        }
        Some(current)
    }

    /// The child of `module` named `name`: a function when `last`, a module or a type otherwise.
    fn module_child(&self, module: DefId, name: Symbol, last: bool) -> Option<DefId> {
        use rustc_hir::def::DefKind;
        let children = match module.as_local() {
            Some(local) => self.tcx.module_children_local(local),
            None => self.tcx.module_children(module),
        };
        children
            .iter()
            .filter(|child| child.ident.name == name)
            .filter_map(|child| child.res.opt_def_id())
            .find(|id| {
                let kind = self.tcx.def_kind(*id);
                if last {
                    matches!(kind, DefKind::Fn | DefKind::AssocFn)
                } else {
                    matches!(
                        kind,
                        DefKind::Mod | DefKind::Struct | DefKind::Enum | DefKind::Union
                    )
                }
            })
    }

    /// The error of a failed verification of `system` (the whole or a part), at the obligation
    /// the report shows refuted, if it does.
    fn verification_error(
        &self,
        system: &chc::System,
        err: &chc::CheckSatError,
        refuted: Option<rustc_span::Span>,
    ) -> rustc_errors::Diag<'tcx> {
        let message = format!("verification error: {:?}", err);
        let mut diag = match refuted {
            Some(span) => self.tcx.dcx().struct_span_err(span, message),
            None => self.tcx.dcx().struct_err(message),
        };
        // `z3` reports what it cannot read as `(error …)` lines.
        let unread = matches!(err, chc::CheckSatError::Error { stdout, .. } if stdout.contains("(error "))
            && chc::Config::from_env().is_z3()
            && system.needs_pcsat();
        if unread {
            diag.help(
                "the query has forall sorts or sequences, which `z3` does not read; PCSat, the \
                 CHC solver of CoAR, does: set `THRUST_SOLVER` to the PCSat wrapper of Thrust \
                 (`tests/thrust-pcsat-wrapper` in its repository), which runs the CoAR image \
                 `COAR_IMAGE` in Docker",
            );
        }
        diag
    }

    /// Names the options that say more of the failures `errs`: which obligation is refuted, unless
    /// the report shows it (`refutations_shown`), and which is not decided, unless each goal is a
    /// part (`by_goal`).
    fn note_options_saying_more(
        &self,
        errs: &[&chc::CheckSatError],
        refutations_shown: bool,
        by_goal: bool,
    ) {
        let refuted = errs
            .iter()
            .any(|err| matches!(err, chc::CheckSatError::Unsat));
        if refuted && !refutations_shown {
            self.tcx.dcx().note(
                "thrust: set `THRUST_REPORT=1` to see which obligation fails, where, and, if `z3` \
                 reads the query, the values it fails at",
            );
        }
        if refuted && self.crate_locks_mutexes() {
            self.tcx.dcx().note(
                "thrust: what a `Mutex` holds is known by an invariant of its value alone. An exact \
                 count of what several threads did does not follow from one, and a contract over a \
                 type parameter `T` has to require `thrust_threads::lock_invariant::<T>(*mutex, \
                 value)` of a value that the function leaves in a `Mutex<T>`",
            );
        }
        let undecided = errs.iter().any(|err| {
            matches!(
                err,
                chc::CheckSatError::Timeout(_) | chc::CheckSatError::Unknown { .. }
            )
        });
        if undecided && !by_goal {
            self.tcx.dcx().note(
                "thrust: set `THRUST_SPLIT=1` and `THRUST_SPLIT_GOALS=1` to solve each obligation on \
                 its own and see which is not decided",
            );
        }
    }

    /// Solves each part of the system that shares no unknown with the rest on its own
    /// (`THRUST_SPLIT`), reports the failing ones with the code their clauses come from and, with
    /// `report`, reports the parts as without `THRUST_SPLIT`.
    fn solve_parts(&self, jobs: usize, report: Option<&crate::report::Config>) {
        let system = self.system.borrow();
        let (clauses, kind) = self.parts_to_solve(&system);
        let goals: Vec<Vec<crate::report::GoalLocation>> = match kind {
            crate::report::Parts::Classes => clauses.iter().map(|_| Vec::new()).collect(),
            crate::report::Parts::GoalCones | crate::report::Parts::GoalsApart => {
                let all = system
                    .goal_clauses()
                    .expect("the goal cones of these parts were computed from the same goals");
                let locate = |ids: &Vec<chc::ClauseId>| {
                    crate::report::goal_locations(self.tcx, &system, &all, ids)
                };
                clauses.iter().map(locate).collect()
            }
        };
        let shown: Vec<Vec<String>> = goals
            .iter()
            .map(|goals| goals.iter().map(|goal| goal.shown.clone()).collect())
            .collect();
        let parts = system.solve_parts(jobs, clauses, &shown, &self.pass_options);
        let summaries: Vec<crate::report::Part> = parts
            .iter()
            .zip(goals)
            .enumerate()
            .map(|(id, (part, goals))| crate::report::Part::new(self.tcx, &system, id, part, goals))
            .collect();
        let refuted = match report {
            Some(config) => self.report_parts(config, jobs, &system, &parts, &summaries),
            None => vec![crate::report::Refuted::No; parts.len()],
        };
        let mut failed = Vec::new();
        for ((part, summary), refuted) in parts.iter().zip(&summaries).zip(refuted) {
            let Err(err) = &part.result else {
                continue;
            };
            failed.push(err);
            let refuted = match refuted {
                crate::report::Refuted::AsError => continue,
                crate::report::Refuted::At(span) => Some(span),
                crate::report::Refuted::No => None,
            };
            // Without a refutation, the error is at the one goal of the part, or at the code of
            // the part: its first function, the others labelled.
            let goal = refuted.or_else(|| summary.only_goal());
            let code = summary.functions.first().map(|f| f.head);
            let mut diag = self.verification_error(
                &system.part(&part.clauses, &self.pass_options),
                err,
                goal.or(code),
            );
            if goal.is_none() {
                for f in summary.functions.iter().skip(1) {
                    diag.span_label(f.head, format!("`{}` is in this part too", f.r#fn));
                }
            }
            diag.with_note(summary.error_note(self.tcx, &summaries))
                .emit();
        }
        crate::report::emit_part_notes(self.tcx, &summaries, kind);
        let refutations_shown = report.is_some_and(|config| config.requests().proof);
        let by_goal = kind == crate::report::Parts::GoalCones;
        self.note_options_saying_more(&failed, refutations_shown, by_goal);
    }

    /// The parts of `system` to solve on their own ([`chc::passes::split`]), each goal of a
    /// function marked `#[thrust::split_goals]` set apart. When the cones asked for are not taken,
    /// a note says why.
    fn parts_to_solve(
        &self,
        system: &chc::System,
    ) -> (Vec<Vec<chc::ClauseId>>, crate::report::Parts) {
        let marked = |id: chc::ClauseId| {
            crate::report::Provenance::of(&system.clauses[id].debug_info)
                .def
                .is_some_and(|def| splits_goals(self.tcx, def))
        };
        let split = chc::passes::split(system, &self.pass_options, marked);
        if let Some((why, asked_by)) = split.not_horn {
            crate::report::emit_not_horn_note(self.tcx, system, why, asked_by);
        }
        (split.parts, split.kind)
    }

    /// Reports the parts refuted, as without `THRUST_SPLIT`: each is solved once more on its own,
    /// asked for what the report needs. Returns how the report shows the refutation of each part.
    fn report_parts(
        &self,
        config: &crate::report::Config,
        jobs: usize,
        system: &chc::System,
        parts: &[chc::passes::Part],
        summaries: &[crate::report::Part],
    ) -> Vec<crate::report::Refuted> {
        // Each part refuted is solved once more on its own, for its refutation, and each part
        // solved for its model when the report shows its unknowns; the report reads them over the
        // whole system, whose parts keep the clause ids. A solver that gives neither is not
        // asked again.
        let requests = config.requests();
        let solver = chc::Config::from_env();
        let evidence = solver.answers(requests);
        let shown = |part: &chc::passes::Part| {
            let defs = system
                .pred_vars_of(&part.clauses)
                .into_iter()
                .filter_map(|p| self.template_sites.get(&p).map(|site| site.def()));
            defs.into_iter().any(|def| config.reports(self.tcx, def))
        };
        let asked: Vec<crate::report::Asked> = parts
            .iter()
            .enumerate()
            .filter_map(|(i, part)| {
                let refuted = match part.result {
                    Ok(()) if requests.model && evidence && shown(part) => false,
                    Err(chc::CheckSatError::Unsat) if requests.proof => true,
                    _ => return None,
                };
                Some(crate::report::Asked {
                    part: i + 1,
                    clauses: part.clauses.clone(),
                    refuted,
                })
            })
            .collect();
        // A refuted part of a solver that gives no refutation is refuted by `z3` when it reads it.
        let options = &self.pass_options;
        let mut answers = chc::passes::in_parallel(jobs, asked.len(), |i| {
            let part = system.part(&asked[i].clauses, options);
            if evidence {
                return part.solve_part_with(&solver, requests, options);
            }
            let mut answer = chc::Answer::of(Err(chc::CheckSatError::Unsat));
            if solver.asks_z3_to_refute(requests) {
                part.explain_refutation(&solver, &mut answer, options);
            }
            answer
        });
        if answers.is_empty() {
            answers.push(chc::Answer::of(Ok(())));
        }
        // The templates and constraints of every part are shown, solved again or not.
        let spans = self.report(config, system, &answers, &asked, summaries);
        let mut refuted = vec![crate::report::Refuted::No; parts.len()];
        for (a, span) in asked.iter().zip(spans) {
            refuted[a.part - 1] = span;
        }
        refuted
    }

    fn report(
        &self,
        config: &crate::report::Config,
        system: &chc::System,
        answers: &[chc::Answer],
        asked: &[crate::report::Asked],
        parts: &[crate::report::Part],
    ) -> Vec<crate::report::Refuted> {
        let contracts = self
            .defs
            .iter()
            .filter_map(|(def_id, def_ty)| {
                let rty = match def_ty {
                    DefTy::Concrete(rty, _) => rty,
                    DefTy::Generic(generic) => generic.rty.as_ref()?,
                    DefTy::Deferred(_) => return None,
                };
                Some((def_id.as_local()?, rty.ty.as_function()?))
            })
            .collect();
        let blocks = self
            .basic_blocks
            .iter()
            .flat_map(|(key, blocks)| {
                blocks
                    .iter()
                    .map(move |(bb, def)| (key.local_def_id, *bb, &def.ty))
            })
            .collect();
        let body_checks = self.body_checks.snapshot();
        let called_fns = self.called_fns.snapshot();
        let input = crate::report::Input {
            system,
            contracts,
            blocks,
            answers,
            asked,
            template_sites: &self.template_sites,
            template_vars: &self.template_vars,
            contract_annotations: &self.contract_annotations,
            invariant_annotations: &self.invariant_annotations,
            assumptions: &self.assumptions,
            body_checks: &body_checks,
            called_fns: &called_fns,
            parts,
            pass_options: &self.pass_options,
        };
        crate::report::emit(self.tcx, config, &input)
    }

    /// Computes the signature of the function using the given `body`.
    ///
    /// This works like `self.tcx.fn_sig(def_id).instantiate_identity().skip_binder()`,
    /// but extracts parameter and return types directly from the given `body` to obtain a signature that
    /// reflects potential type instantiations happened after `optimized_mir`.
    pub fn fn_sig_with_body(&self, def_id: DefId, body: &mir::Body<'tcx>) -> mir_ty::FnSig<'tcx> {
        let ty = self.tcx.type_of(def_id).instantiate_identity();
        let sig = if let mir_ty::TyKind::Closure(_, substs) = ty.kind() {
            substs.as_closure().sig().skip_binder()
        } else {
            ty.fn_sig(self.tcx).skip_binder()
        };

        self.tcx.mk_fn_sig(
            body.args_iter().map(|arg| body.local_decls[arg].ty),
            body.return_ty(),
            sig.c_variadic,
            sig.safety,
            sig.abi,
        )
    }

    /// Computes the signature of the function.
    ///
    /// This works like `self.tcx.fn_sig(def_id).instantiate_identity().skip_binder()`,
    /// but extracts parameter and return types directly from [`mir::Body`] to obtain a signature that
    /// reflects the actual type of lifted closure functions.
    pub fn fn_sig(&self, def_id: DefId) -> mir_ty::FnSig<'tcx> {
        let body = self.tcx.optimized_mir(def_id);
        self.fn_sig_with_body(def_id, body)
    }

    fn extract_path_with_attr(
        &self,
        local_def_id: LocalDefId,
        attr_path: &[Symbol],
    ) -> Option<DefId> {
        self.extract_path_and_args_with_attr(local_def_id, attr_path)
            .map(|(def_id, _)| def_id)
    }

    /// The logic function that is the variant of the lemma companion `companion`, and the generic
    /// arguments it is written with, in the companion's own parameter space (the variant's
    /// wrapper, `#[thrust::lemma_variant_wrapper]`, has the lemma's generics).
    pub fn lemma_variant_of(
        &self,
        companion: DefId,
    ) -> Option<(DefId, mir_ty::GenericArgsRef<'tcx>)> {
        self.lemma_variants.get(&companion).copied()
    }

    /// Records the variant of the lemma companion that the wrapper `local_def_id` names, if it is
    /// a `#[thrust::lemma_variant_wrapper]`; see [`Analyzer::lemma_variant_of`].
    pub fn collect_lemma_variant(&mut self, local_def_id: LocalDefId) {
        let wrapper_path = analyze::annot::lemma_variant_wrapper_path();
        if !analyze::annot::has_thrust_attr(self.tcx, local_def_id.to_def_id(), &wrapper_path) {
            return;
        }
        let companion_path = analyze::annot::lemma_variant_companion_path();
        let Some((companion, _)) =
            self.extract_path_and_args_with_attr(local_def_id, &companion_path)
        else {
            return;
        };
        let obligation_path = analyze::annot::lemma_variant_obligation_path();
        let Some(variant) = self.extract_path_and_args_with_attr(local_def_id, &obligation_path)
        else {
            return;
        };
        self.lemma_variants.entry(companion).or_insert(variant);
    }

    /// The definition a statement of `local_def_id`'s body marked with `attr_path` names, and the
    /// generic arguments it is written with, as type checking resolved them.
    pub fn extract_path_and_args_with_attr(
        &self,
        local_def_id: LocalDefId,
        attr_path: &[Symbol],
    ) -> Option<(DefId, mir_ty::GenericArgsRef<'tcx>)> {
        let body = self.tcx.hir_maybe_body_owned_by(local_def_id)?;

        for stmt in contract_stmts(body.value) {
            if self
                .tcx
                .hir_attrs(stmt.hir_id)
                .iter()
                .all(|attr| !attr.path_matches(attr_path))
            {
                continue;
            }
            let rustc_hir::StmtKind::Semi(expr) = stmt.kind else {
                self.tcx.dcx().span_err(
                    stmt.span,
                    "annotated path is expected to be a semi statement",
                );
                continue;
            };
            let typeck = self.tcx.typeck(local_def_id);
            if let Some(clause) = inferred_clause_closure(expr) {
                let mir_ty::TyKind::Closure(def_id, args) = *typeck.node_type(clause.hir_id).kind()
                else {
                    unreachable!("a closure expression has a closure type");
                };
                return Some((def_id, args));
            }
            let rustc_hir::ExprKind::Path(qpath) = expr.kind else {
                self.tcx.dcx().span_err(
                    expr.span,
                    "annotated path is expected to be a path expression",
                );
                continue;
            };
            let rustc_hir::def::Res::Def(_, def_id) = typeck.qpath_res(&qpath, expr.hir_id) else {
                self.tcx.dcx().span_err(
                    expr.span,
                    "annotated path is expected to refer to a definition",
                );
                continue;
            };
            return Some((def_id, typeck.node_args(expr.hir_id)));
        }
        None
    }

    /// Whether the `requires` or `ensures` of `local_def_id` mentions a type parameter: the type
    /// of an expression of its formula function, a called path's (`T::score`) included.
    pub fn contract_names_type_param(&self, local_def_id: LocalDefId) -> bool {
        use mir_ty::TypeVisitableExt as _;
        [
            analyze::annot::requires_path_path(),
            analyze::annot::ensures_path_path(),
        ]
        .iter()
        .filter_map(|path| self.extract_path_with_attr(local_def_id, path))
        .filter_map(|def_id| def_id.as_local())
        .any(|formula_def_id| {
            self.tcx
                .typeck(formula_def_id)
                .node_types()
                .items_in_stable_order()
                .into_iter()
                .any(|(_, ty)| ty.has_param())
        })
    }

    /// The formula functions of the contract written on `def_id`: its `requires` and `ensures`,
    /// or its refinement-type annotations, read from the defs that carry its contract. Empty when
    /// none is written, as for a trait method whose type is inferred from its default body.
    pub fn written_contract_formulas(&self, def_id: DefId) -> Vec<LocalDefId> {
        let mut formulas = Vec::new();
        for spec in self.contract_spec_defs(def_id) {
            for path in [
                analyze::annot::requires_path_path(),
                analyze::annot::ensures_path_path(),
            ] {
                formulas.extend(self.extract_path_with_attr(spec, &path));
            }
            formulas.extend(
                self.extract_refinement_paths(spec)
                    .into_iter()
                    .map(|(_, def_id, _)| def_id),
            );
        }
        formulas
            .into_iter()
            .filter_map(|def_id| def_id.as_local())
            .collect()
    }

    /// Whether the contract `def_id` has at `generic_args`, for `caller_def_id`, ensures the type
    /// invariant of the final value of its `&mut` parameter `idx` where that type has one, read
    /// from the def that gives the contract there, as [`Analyzer::def_ty_with_args`] picks it. A
    /// def registered with its contract built in (an impl method with its own contract) gives
    /// its own.
    pub fn ensures_final_invariant_at(
        &mut self,
        def_id: DefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        caller_def_id: DefId,
        idx: usize,
    ) -> bool {
        let spec = match self.defs.get(&def_id) {
            Some(DefTy::Generic(generic)) => Some((
                generic.local_def_id,
                generic.spec_args(self.tcx, generic_args),
            )),
            Some(DefTy::Deferred(specs)) => specs.iter().find_map(|spec| {
                Some((
                    spec.local_def_id,
                    self.spec_args(spec, def_id, generic_args, caller_def_id)?,
                ))
            }),
            Some(DefTy::Concrete(..)) | None => {
                def_id.as_local().map(|local| (local, generic_args))
            }
        };
        let Some((spec, args)) = spec else {
            return false;
        };
        let mut analyzer = self.local_def_analyzer(spec);
        analyzer.owner_fn_id(caller_def_id).generic_args(args);
        analyzer.ensures_final_invariant(idx)
    }

    /// The type invariants the contract of the non-generic `local_def_id` requires of its
    /// parameters ([`local_def::Analyzer::required_type_invariants`]).
    pub fn required_type_invariants(
        &mut self,
        local_def_id: LocalDefId,
    ) -> Vec<(
        rty::FunctionParamIdx,
        rty::Refinement<rty::FunctionParamIdx>,
    )> {
        self.local_def_analyzer(local_def_id)
            .required_type_invariants()
    }

    /// The defs whose expected types give the contract of `def_id`: itself, or the extern specs
    /// of it. Empty for a def with no body-carried contract.
    pub fn contract_spec_defs(&self, def_id: DefId) -> Vec<LocalDefId> {
        match self.defs.get(&def_id) {
            Some(DefTy::Generic(generic)) => vec![generic.local_def_id],
            Some(DefTy::Deferred(specs)) => specs.iter().map(|spec| spec.local_def_id).collect(),
            Some(DefTy::Concrete(..)) | None => Vec::new(),
        }
    }

    fn extract_require_annot(
        &self,
        local_def_id: LocalDefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        owner_fn_id: DefId,
    ) -> Option<(DefId, chc::Formula<rty::FunctionParamIdx>)> {
        let (formula_def_id, formula_fn) = self.contract_formula_fn_with_args(
            local_def_id,
            &analyze::annot::requires_path_path(),
            generic_args,
            owner_fn_id,
        )?;
        Some((formula_def_id, formula_fn.to_require_formula()))
    }

    fn extract_ensure_annot(
        &self,
        local_def_id: LocalDefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        owner_fn_id: DefId,
    ) -> Option<(
        DefId,
        chc::Formula<rty::RefinedTypeVar<rty::FunctionParamIdx>>,
    )> {
        let (formula_def_id, formula_fn) = self.contract_formula_fn_with_args(
            local_def_id,
            &analyze::annot::ensures_path_path(),
            generic_args,
            owner_fn_id,
        )?;
        Some((formula_def_id, formula_fn.to_ensure_formula()))
    }

    /// Collects every `#[thrust::refinement_path(..)]` path statement in the
    /// function body, returning each type position, the formula function there and the generic
    /// arguments its path is written with.
    fn extract_refinement_paths(
        &self,
        local_def_id: LocalDefId,
    ) -> Vec<(rty::TypePosition, DefId, mir_ty::GenericArgsRef<'tcx>)> {
        let mut out = Vec::new();
        let Some(body) = self.tcx.hir_maybe_body_owned_by(local_def_id) else {
            return out;
        };
        let rustc_hir::ExprKind::Block(block, _) = body.value.kind else {
            return out;
        };
        let attr_path = analyze::annot::refinement_path_path();
        let typeck = self.tcx.typeck(local_def_id);
        for stmt in block.stmts {
            let Some(attr) = self
                .tcx
                .hir_attrs(stmt.hir_id)
                .iter()
                .find(|attr| attr.path_matches(&attr_path))
            else {
                continue;
            };
            let ts = analyze::annot::extract_annot_tokens(attr.clone());
            let position = analyze::annot::parse_type_position(&ts);

            let rustc_hir::StmtKind::Semi(expr) = stmt.kind else {
                self.tcx.dcx().span_err(
                    stmt.span,
                    "annotated path is expected to be a semi statement",
                );
                continue;
            };
            let rustc_hir::ExprKind::Path(qpath) = expr.kind else {
                self.tcx.dcx().span_err(
                    expr.span,
                    "annotated path is expected to be a path expression",
                );
                continue;
            };
            let rustc_hir::def::Res::Def(_, def_id) = typeck.qpath_res(&qpath, expr.hir_id) else {
                self.tcx.dcx().span_err(
                    expr.span,
                    "annotated path is expected to refer to a definition",
                );
                continue;
            };
            out.push((position, def_id, typeck.node_args(expr.hir_id)));
        }
        out
    }

    /// The clauses of the formula function `def_id` as written, read off the tail of its body
    /// (the macros conjoin the clauses of an annotation into one); the function where it has no
    /// tail.
    fn written_spans(&self, def_id: DefId) -> Vec<rustc_span::Span> {
        let body = def_id
            .as_local()
            .and_then(|def| self.tcx.hir_maybe_body_owned_by(def));
        let tail = body.and_then(|body| match body.value.kind {
            rustc_hir::ExprKind::Block(block, _) => block.expr,
            _ => None,
        });
        match tail {
            Some(tail) => written_clauses(tail),
            None => vec![self.tcx.def_span(def_id)],
        }
    }

    /// Keeps the `assume!` of `site` for the report and warns at it, once for each use, which its
    /// formula function identifies also where several share a span (one macro's expansion).
    pub fn record_assumption(&mut self, site: AssumeSite) {
        if self.assumptions.iter().any(|a| a.formula == site.formula) {
            return;
        }
        self.assumptions.push(site);
        self.tcx
            .dcx()
            .struct_span_warn(site.span, "`assume!` is assumed without proof")
            .with_note("what is verified after it holds only if it does")
            .emit();
    }

    /// See [`BodyChecks`].
    pub fn body_checks(&self) -> BodyChecks {
        self.body_checks.clone()
    }

    /// See [`CalledFns`].
    pub fn called_fns(&self) -> CalledFns {
        self.called_fns.clone()
    }

    /// Keeps where the written invariant of the loop at `header` of `def` is annotated, from the
    /// formula functions of its `invariant!`s.
    pub fn record_invariant_annotations(
        &mut self,
        def: LocalDefId,
        header: BasicBlock,
        formulas: impl Iterator<Item = LocalDefId>,
    ) {
        let spans = formulas
            .flat_map(|f| self.written_spans(f.to_def_id()))
            .collect();
        self.invariant_annotations.insert((def, header), spans);
    }

    /// Where a contract is annotated, from the companions it is read from: `requires`,
    /// `ensures`, and each refinement at its position.
    pub fn contract_annotations(
        &self,
        requires: Option<DefId>,
        ensures: Option<DefId>,
        refinements: impl Iterator<Item = (rty::TypePosition, DefId)>,
    ) -> ContractAnnotations {
        let spans = |def_id: DefId| self.written_spans(def_id);
        let mut annotations = ContractAnnotations {
            requires: requires.into_iter().flat_map(spans).collect(),
            ensures: ensures.into_iter().flat_map(spans).collect(),
            params: BTreeMap::new(),
        };
        for (position, def_id) in refinements {
            match position.steps().first() {
                Some(rty::TypePositionStep::Return) => annotations.ensures.extend(spans(def_id)),
                Some(rty::TypePositionStep::Param(idx)) => {
                    annotations.requires.extend(spans(def_id));
                    let param = annotations.params.entry(*idx).or_default();
                    param.extend(spans(def_id));
                }
                _ => annotations.requires.extend(spans(def_id)),
            }
        }
        annotations
    }

    /// Keeps where the written contract of `def_id` is annotated, for the report.
    pub fn record_contract_annotations(&mut self, def_id: DefId, annotations: ContractAnnotations) {
        if annotations.requires.is_empty() && annotations.ensures.is_empty() {
            return;
        }
        self.contract_annotations.insert(def_id, annotations);
    }

    /// Resolves every `#[thrust::refinement_path(..)]` annotation into a
    /// positioned refinement, by translating the referenced formula function, which it returns
    /// too.
    pub fn extract_refinement_annots(
        &self,
        local_def_id: LocalDefId,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        owner_fn_id: DefId,
    ) -> Vec<(
        rty::TypePosition,
        DefId,
        rty::Refinement<rty::FunctionParamIdx>,
    )> {
        let mut out = Vec::new();
        for (position, def_id, path_args) in self.extract_refinement_paths(local_def_id) {
            let Some(formula_def_id) = def_id.as_local() else {
                panic!(
                    "refinement_path annotation is expected to refer to a local def, but found: {:?}",
                    def_id
                );
            };
            let args = self.marker_path_args(local_def_id, path_args, generic_args);
            let Some(formula_fn) = self.formula_fn_with_args(formula_def_id, args, owner_fn_id)
            else {
                panic!(
                    "refinement_path annotation {:?} is not a formula function",
                    formula_def_id
                );
            };
            out.push((position, def_id, formula_fn.to_refinement()));
        }
        out
    }

    /// Whether the given `def_id` corresponds to a method of a trait.
    /// Whether the given `def_id` corresponds to a method of one of the `Fn` traits.
    fn is_fn_trait_method(&self, def_id: DefId) -> bool {
        self.tcx
            .opt_associated_item(def_id)
            .and_then(|item| item.trait_container(self.tcx))
            .and_then(|trait_did| self.tcx.fn_trait_kind_from_def_id(trait_did))
            .is_some()
    }
}
