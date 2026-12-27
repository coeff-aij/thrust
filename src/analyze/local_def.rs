//! Analyze a local definition.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use rustc_index::bit_set::DenseBitSet;
use rustc_index::IndexVec;
use rustc_middle::mir::{self, BasicBlock, Body, Local};
use rustc_middle::ty::{self as mir_ty, TyCtxt, TypeAndMut};
use rustc_mir_dataflow::impls::{
    EverInitializedPlaces, MaybeInitializedPlaces, MaybeLiveLocals, MaybeUninitializedPlaces,
};
use rustc_mir_dataflow::move_paths::{MoveData, MovePathIndex};
use rustc_mir_dataflow::{Analysis as _, MaybeReachable};
use rustc_span::def_id::{DefId, LocalDefId};

use crate::analyze;
use crate::analyze::did_cache::InvariantMarker;
use crate::chc;
use crate::pretty::PrettyDisplayExt as _;
use crate::refine::{self, BasicBlockType, TypeBuilder};
use crate::rty;

fn stmt_str_literal(stmt: &rustc_hir::Stmt) -> Option<String> {
    use rustc_ast::LitKind;
    use rustc_hir::{Expr, ExprKind, Stmt, StmtKind};

    match stmt {
        Stmt {
            kind:
                StmtKind::Semi(Expr {
                    kind:
                        ExprKind::Lit(rustc_hir::Lit {
                            node: LitKind::Str(symbol, _),
                            ..
                        }),
                    ..
                }),
            ..
        } => Some(symbol.to_string()),
        _ => None,
    }
}

pub(super) fn is_annotated_as_extern_spec_fn_impl(tcx: &TyCtxt, local_def_id: &LocalDefId) -> bool {
    analyze::annot::has_thrust_attr(
        *tcx,
        local_def_id.to_def_id(),
        &analyze::annot::extern_spec_fn_path(),
    )
}

/// Extract the target DefId and the generic arguments the spec's own tail call reached it
/// with, from a `#[thrust::extern_spec_fn]` function.
///
/// The target is identified as the tail call expression (last expression without
/// semicolon) in the function body block. The arguments are in the target's own parameter
/// space (e.g. `[T, usize, Global]` for a spec of `Vec::index` fixing `Idx = usize`); a
/// position that is not one of the spec's own type parameters is one the spec's own source
/// fixed to a concrete type, and [`Analyzer::def_ty_with_args`] uses this to tell whether a
/// later call's actual instantiation is the one the spec covers.
pub(super) fn extern_spec_fn_target_def_id_impl<'tcx>(
    tcx: &TyCtxt<'tcx>,
    local_def_id: &LocalDefId,
    mir_body: &Body<'tcx>,
) -> (DefId, mir_ty::GenericArgsRef<'tcx>) {
    let hir_node = tcx.hir_node_by_def_id(*local_def_id);
    let hir_body_id = match hir_node {
        rustc_hir::Node::Item(item) => {
            let rustc_hir::ItemKind::Fn { body: body_id, .. } = item.kind else {
                panic!("extern_spec_fn must be a function");
            };
            body_id
        }
        rustc_hir::Node::ImplItem(impl_item) => {
            let rustc_hir::ImplItemKind::Fn(_, body_id) = impl_item.kind else {
                panic!("extern_spec_fn must be a function");
            };
            body_id
        }
        rustc_hir::Node::TraitItem(trait_item) => {
            let rustc_hir::TraitItemKind::Fn(_, rustc_hir::TraitFn::Provided(body_id)) =
                trait_item.kind
            else {
                panic!("extern_spec_fn must be a function with a body");
            };
            body_id
        }
        _ => panic!("extern_spec_fn must be a function item or impl item"),
    };

    let hir_body = tcx.hir_body(hir_body_id);

    // The body is a block; the tail expression is the function call to the target.
    let rustc_hir::ExprKind::Block(block, _) = &hir_body.value.kind else {
        panic!("extern_spec_fn body must be a block");
    };
    let tail_expr = block
        .expr
        .expect("extern_spec_fn block must end with a tail call expression");

    let rustc_hir::ExprKind::Call(func_expr, _) = &tail_expr.kind else {
        panic!("extern_spec_fn tail expression must be a function call");
    };
    let rustc_hir::ExprKind::Path(qpath) = &func_expr.kind else {
        panic!("extern_spec_fn call must be a path expression");
    };

    let typeck_result = tcx.typeck(local_def_id);
    let hir_id = func_expr.hir_id;
    let rustc_hir::def::Res::Def(_, def_id) = typeck_result.qpath_res(qpath, hir_id) else {
        panic!("extern_spec_fn call must resolve to a definition");
    };

    let args = typeck_result.node_args(hir_id);
    let typing_env = mir_body.typing_env(*tcx);
    let instance = mir_ty::Instance::try_resolve(*tcx, typing_env, def_id, args).unwrap();
    if let Some(instance) = instance {
        (instance.def_id(), instance.args)
    } else {
        (def_id, args)
    }
}

/// The error for `#[thrust::unreachable]` with another contract, written on the function or in
/// the extern spec the `requires`/`ensures` macros make of it.
pub const UNREACHABLE_WITH_CONTRACT_ERROR: &str = "`#[thrust::unreachable]` is a whole contract, \
     `requires(false)` with `ensures(true)`: it takes no `requires`, `ensures` or \
     `#[thrust::callable]`";

/// An implementation of the typing of local definitions.
///
/// The current implementation only applies to function definitions. The entry point is
/// [`Analyzer::run`], which generates constraints during typing, given the expected type of the function.
pub struct Analyzer<'tcx, 'ctx> {
    ctx: &'ctx mut analyze::Analyzer<'tcx>,
    tcx: TyCtxt<'tcx>,

    local_def_id: LocalDefId,
    pub owner_fn_id: DefId,
    /// `owner_fn_id`'s generic arguments at the extern spec's own tail call, in `owner_fn_id`'s
    /// parameter space; `None` when this def is not an extern spec (then `owner_fn_id` is its
    /// own def_id and every call to it already shares its full generic space).
    pub owner_fn_id_args: Option<mir_ty::GenericArgsRef<'tcx>>,

    body: Body<'tcx>,
    /// the instantiation of the def's generic parameters being analyzed, also used
    /// to substitute HIR types during translation in [`crate::analyze::annot_fn`]
    generic_args: mir_ty::GenericArgsRef<'tcx>,
    drop_points: HashMap<BasicBlock, analyze::basic_block::DropPoints>,
    /// The variables formulas name in the windows of two-phase borrows, found before the body is
    /// rewritten.
    window_reads: analyze::two_phase_borrow::WindowReads<'tcx>,
    type_builder: TypeBuilder<'tcx>,
}

/// The local that the statement at `statement_index` of `data` assigns as a whole.
fn assigned_local(data: &mir::BasicBlockData<'_>, statement_index: usize) -> Option<Local> {
    match &data.statements.get(statement_index)?.kind {
        mir::StatementKind::Assign(assign) => assign.0.as_local(),
        _ => None,
    }
}

/// The locals that the move paths `paths` are parts of.
fn locals_of<'tcx>(
    paths: impl Iterator<Item = MovePathIndex>,
    move_data: &MoveData<'tcx>,
) -> HashSet<Local> {
    paths
        .map(|path| move_data.move_paths[path].place.local)
        .collect()
}

impl<'tcx, 'ctx> Analyzer<'tcx, 'ctx> {
    pub fn analyze_predicate_definition(&self) {
        if self.ctx.is_derived_predicate(self.local_def_id.to_def_id()) {
            // Declared at each impl that leaves it out, when that instance is emitted.
            return;
        }
        let (sig, body) = self.predicate_definition();
        self.ctx.system.borrow_mut().push_pred_define(
            refine::user_defined_pred(self.tcx, self.local_def_id.to_def_id()),
            sig,
            body,
        );
    }

    /// The signature and the SMT-LIB2 body of a `#[thrust_macros::predicate]`.
    ///
    /// The signature is read off the (possibly instantiated) body, so setting
    /// [`Self::generic_args`] first yields the signature at that instantiation.
    pub fn predicate_definition(&self) -> (chc::UserDefinedPredSig, String) {
        // function's body
        use rustc_hir::{Block, Expr, ExprKind};

        let hir_body = self.tcx.hir_maybe_body_owned_by(self.local_def_id).unwrap();

        let predicate_body = match hir_body.value {
            Expr {
                kind: ExprKind::Block(Block { stmts, .. }, _),
                ..
            } => stmts
                .iter()
                .find_map(stmt_str_literal)
                .expect("invalid predicate definition: no string literal was found."),
            _ => panic!("expected function body, got: {hir_body:?}"),
        };

        (self.predicate_signature(), predicate_body)
    }

    /// The signature of a `#[thrust_macros::predicate]`, read off the (possibly instantiated)
    /// body as in [`Self::predicate_definition`].
    pub fn predicate_signature(&self) -> chc::UserDefinedPredSig {
        let arg_names = self
            .tcx
            .fn_arg_idents(self.local_def_id.to_def_id())
            .iter()
            .map(|ident| {
                ident
                    .expect("predicate arguments must be named")
                    .name
                    .to_string()
            });

        let sig = self
            .ctx
            .fn_sig_with_body(self.local_def_id.to_def_id(), &self.body);
        let arg_sorts = sig
            .inputs()
            .iter()
            .map(|input_ty| self.type_builder.build(*input_ty).to_sort());

        chc::UserDefinedPredSig::from(arg_names.into_iter().zip(arg_sorts).collect::<Vec<_>>())
    }

    /// Whether the def comes from the injected `std.rs`. The bodies there are the specification
    /// library's own proofs, such as the laws its impls prove; they are checked once, by compiling
    /// `std.rs` as an ordinary source file, rather than again in every crate.
    pub fn is_injected_std(&self) -> bool {
        analyze::is_injected_std(self.tcx, self.local_def_id)
    }

    /// Whether the def is `#[thrust::trusted]`, also through `#[thrust::unreachable]`.
    pub fn is_annotated_as_trusted(&self) -> bool {
        analyze::is_trusted(self.tcx, self.local_def_id.to_def_id())
    }

    pub fn is_annotated_as_unreachable(&self) -> bool {
        analyze::is_annotated_as_unreachable(self.tcx, self.local_def_id.to_def_id())
    }

    /// Whether the def has the contract of `#[thrust::unreachable]`, also as a derived
    /// `Debug::fmt` ([`analyze::is_taken_as_unreachable`]).
    pub fn is_taken_as_unreachable(&self) -> bool {
        analyze::is_taken_as_unreachable(self.tcx, self.local_def_id.to_def_id())
    }

    pub fn is_annotated_as_callable(&self) -> bool {
        analyze::annot::has_thrust_attr(
            self.tcx,
            self.local_def_id.to_def_id(),
            &analyze::annot::callable_path(),
        )
    }

    /// Whether the def is the `drop` method of a `Drop` impl. Rust runs it wherever a value of the
    /// type is dropped, also in code Thrust does not analyze, so as in Verus it takes no
    /// precondition: it is checked under `requires(true)`, and no drop can panic.
    pub fn is_crate_destructor(&self) -> bool {
        let Some(impl_def_id) = self.tcx.impl_of_assoc(self.local_def_id.to_def_id()) else {
            return false;
        };
        self.tcx.trait_id_of_impl(impl_def_id) == self.tcx.lang_items().drop_trait()
    }

    /// Whether the def carries a written contract: a `requires` or an `ensures` (also through
    /// `#[thrust::callable]` or `#[thrust::unreachable]`), or a refinement of a parameter or of the
    /// result (`param`, `ret`, `sig`).
    pub fn has_contract_annotation(&self) -> bool {
        let has_path = |path: &[rustc_span::Symbol]| {
            self.ctx
                .extract_path_with_attr(self.local_def_id, path)
                .is_some()
        };
        self.is_annotated_as_callable()
            || self.is_taken_as_unreachable()
            || has_path(&analyze::annot::requires_path_path())
            || has_path(&analyze::annot::ensures_path_path())
            || !self
                .ctx
                .extract_refinement_paths(self.local_def_id)
                .is_empty()
    }

    /// Stops at `#[thrust::callable]` with a `requires` or an `ensures`, which would be read by
    /// nothing. A def whose contract is built is checked there ([`Self::expected_ty`]); an extern
    /// spec's is built only where a call takes it.
    pub fn reject_callable_with_contract(&self) {
        let written = [
            analyze::annot::requires_path_path(),
            analyze::annot::ensures_path_path(),
        ]
        .iter()
        .any(|path| {
            self.ctx
                .extract_path_with_attr(self.local_def_id, path)
                .is_some()
        });
        if self.is_annotated_as_callable() && written {
            self.fatal_callable_with_contract();
        }
    }

    fn fatal_callable_with_contract(&self) -> ! {
        self.tcx.dcx().span_fatal(
            self.tcx.def_span(self.local_def_id),
            "`#[thrust::callable]` is a whole contract, `requires(true)` with `ensures(true)`: it \
             takes no `requires` or `ensures`, of its own or of the trait method it implements",
        )
    }

    pub fn is_annotated_as_extern_spec_fn(&self) -> bool {
        is_annotated_as_extern_spec_fn_impl(&self.tcx, &self.local_def_id)
    }

    /// Whether this is the extern spec of a function of this crate that takes ghost const
    /// arguments ([`analyze::ghost_const`]).
    pub fn targets_ghost_consts(&self) -> bool {
        self.is_annotated_as_extern_spec_fn()
            && self.owner_fn_id.is_local()
            && !analyze::ghost_const::ghost_consts(self.ctx, self.owner_fn_id).is_empty()
    }

    pub fn is_annotated_as_predicate(&self) -> bool {
        analyze::annot::has_thrust_attr(
            self.tcx,
            self.local_def_id.to_def_id(),
            &analyze::annot::predicate_path(),
        )
    }

    pub fn is_trusted_derive(&self) -> bool {
        let def_id = self.local_def_id.to_def_id();
        analyze::derive::is_trusted(self.ctx, &self.type_builder, def_id)
    }

    /// A trusted derive's contract holds only where the impls of its trait at the fields' types
    /// meet the trait's specification ([`analyze::Analyzer::check_bound_impls`]).
    pub fn check_derived_field_impls(&self) {
        let def_id = self.local_def_id.to_def_id();
        let typing_env = mir_ty::TypingEnv::post_analysis(self.tcx, def_id);
        let bounds = analyze::derive::field_bounds(self.tcx, def_id);
        self.ctx.check_bound_impls(def_id, typing_env, bounds);
    }

    /// Stops at a derived method whose contract would promise a type's invariant of its result
    /// or of a `&mut` parameter's final value. The derive implies its trait's std.rs contract,
    /// not the invariant: a derived `Default` builds its value from the fields' defaults. A
    /// derived `clone` keeps it, since its contract makes the result's model that of `*self`,
    /// whose invariant it requires.
    pub fn check_derive_keeps_invariant(&self) {
        let def_id = self.local_def_id.to_def_id();
        if self.ctx.is_derived_clone(def_id) {
            return;
        }
        if let Some(ty) = self.invariant_in_contract(false) {
            self.tcx.dcx().span_fatal(
                self.tcx.def_span(def_id),
                format!(
                    "the derived `{}` would promise the invariant of `{ty}`, which the derive \
                     does not keep; write the impl",
                    self.tcx.def_path_str(def_id),
                ),
            );
        }
    }

    pub fn is_annotated_as_formula_fn(&self) -> bool {
        analyze::annot::has_thrust_attr(
            self.tcx,
            self.local_def_id.to_def_id(),
            &analyze::annot::formula_fn_path(),
        )
    }

    pub fn is_fully_annotated(&self) -> bool {
        self.ctx.contract_written(self.local_def_id)
    }

    pub fn local_trait_item_id(&self) -> Option<LocalDefId> {
        let impl_item_assoc = self
            .tcx
            .opt_associated_item(self.local_def_id.to_def_id())?;
        let trait_item_id = impl_item_assoc
            .trait_item_def_id
            .and_then(|id| id.as_local())?;

        if trait_item_id == self.local_def_id {
            return None;
        }

        Some(trait_item_id)
    }

    /// The generic arguments the implemented trait method takes for the instantiation
    /// being analyzed.
    pub fn trait_item_args(&self) -> Option<mir_ty::GenericArgsRef<'tcx>> {
        analyze::trait_item_args(
            self.tcx,
            self.local_def_id.to_def_id(),
            self.generic_args,
            self.owner_fn_id,
        )
    }

    pub fn trait_item_ty(&mut self) -> Option<rty::RefinedType> {
        let trait_item_args = self.trait_item_args()?;
        let trait_item_did = self
            .tcx
            .associated_item(self.local_def_id.to_def_id())
            .trait_item_def_id
            .unwrap();
        // The trait method's type must be built under this analysis's actual owner
        // (`self.owner_fn_id`), not under the impl item itself: when the impl item is
        // being re-analyzed as a generic callee (`Analyzer::def_ty_with_args`'s `Analyze`
        // mode, for a call whose type arguments are the caller's own type parameters),
        // `owner_fn_id` has been overridden to the caller so this contract is typed over
        // the caller's abstract sorts. Passing `local_def_id` here instead reintroduces
        // the impl item's own, independently-numbered sorts, which then disagree with
        // the sorts the rest of `expected_ty` (and the caller's own translation of the
        // call) used for the same type parameter.
        self.ctx
            .def_ty_with_args(trait_item_did, trait_item_args, self.owner_fn_id)
    }

    // TODO: Remove this eager precompute together with
    // `Analyzer::known_function_ty_with_args` once formula translation can call a read-only
    // `def_ty_with_args` directly.
    fn precompute_callable_param_contracts(&mut self, sig: &mir_ty::FnSig<'tcx>) {
        let typing_env = analyze::const_param_typing_env(self.tcx, self.owner_fn_id);
        for input_ty in sig.inputs() {
            let inst = self
                .tcx
                .try_normalize_erasing_regions(typing_env, *input_ty)
                .unwrap_or(*input_ty);

            // A callable passed by reference (`g: &mut G` at a closure) is looked up the same way.
            let callable = match inst.kind() {
                mir_ty::TyKind::Ref(_, inner, _) => *inner,
                _ => inst,
            };
            let (fn_def_id, fn_args) = match callable.kind() {
                mir_ty::TyKind::Closure(def_id, args) => {
                    (*def_id, self.tcx.mk_args(args.as_closure().parent_args()))
                }
                mir_ty::TyKind::FnDef(def_id, args) => {
                    self.analyze_named_fn_contracts(vec![(*def_id, *args)]);
                    continue;
                }
                _ => continue,
            };
            if fn_def_id == self.local_def_id.to_def_id() {
                continue;
            }
            let _ = self
                .ctx
                .def_ty_with_args(fn_def_id, fn_args, self.owner_fn_id);
        }
    }

    /// Analyses, at this analysis's arguments, the functions this def's contract names by path
    /// in `pre!`/`post!` (`<F as Deref>::deref` at `F` instantiated), so that the translation
    /// finds their contracts as it finds a callable parameter's. The predicates and logic
    /// functions the contract calls are followed, at the instance each call resolves to, since
    /// their bodies may name functions too.
    fn precompute_named_fn_contracts(&mut self) {
        let mut walk = NamedContractWalk::default();
        for path in [
            analyze::annot::requires_path_path(),
            analyze::annot::ensures_path_path(),
        ] {
            let Some((formula_fn, path_args)) = self
                .ctx
                .extract_path_and_args_with_attr(self.local_def_id, &path)
            else {
                continue;
            };
            let Some(formula_fn) = formula_fn.as_local() else {
                continue;
            };
            let args = self
                .ctx
                .marker_path_args(self.local_def_id, path_args, self.generic_args);
            self.precompute_contracts_named_in(formula_fn, args, &mut walk);
        }
    }

    /// The part of [`Self::precompute_named_fn_contracts`] for the body of `formula_fn` read at
    /// `args` (this analysis's arguments for a contract, the call's for a predicate).
    fn precompute_contracts_named_in(
        &mut self,
        formula_fn: LocalDefId,
        args: mir_ty::GenericArgsRef<'tcx>,
        walk: &mut NamedContractWalk<'tcx>,
    ) {
        // A def already on the path is a recursive call, possibly at growing type arguments
        // (polymorphic recursion); translating it reports that, so it is not followed here.
        if walk.path.contains(&formula_fn) || !walk.done.insert((formula_fn, args)) {
            return;
        }
        walk.path.push(formula_fn);
        let (named, called) = self.fn_items_in_formula_fn(formula_fn, args);
        self.analyze_named_fn_contracts(named);
        for (def_id, args) in called {
            if let Some((local, args)) = self.formula_fn_called(def_id, args) {
                self.precompute_contracts_named_in(local, args, walk);
            }
        }
        walk.path.pop();
    }

    /// The function items `formula_fn`'s body, read at `args`, names in `pre!`/`post!` and the
    /// ones it calls.
    fn fn_items_in_formula_fn(
        &self,
        formula_fn: LocalDefId,
        args: mir_ty::GenericArgsRef<'tcx>,
    ) -> FnItems<'tcx> {
        let def_ids = self.ctx.def_ids();
        let markers = [
            def_ids.closure_precondition(),
            def_ids.closure_postcondition(),
        ];
        let instantiate = |fn_args: mir_ty::GenericArgsRef<'tcx>| {
            if args.is_empty() {
                fn_args
            } else {
                mir_ty::EarlyBinder::bind(fn_args).instantiate(self.tcx, args)
            }
        };
        let typeck = self.tcx.typeck(formula_fn);
        let mut named = Vec::new();
        let mut called = Vec::new();
        for (_, ty) in typeck.node_types().items_in_stable_order() {
            let mir_ty::TyKind::FnDef(def_id, fn_args) = ty.kind() else {
                continue;
            };
            if !markers.contains(&Some(*def_id)) {
                called.push((*def_id, instantiate(fn_args)));
                continue;
            }
            if let mir_ty::TyKind::FnDef(named_id, named_args) = fn_args.type_at(0).kind() {
                named.push((*named_id, instantiate(named_args)));
            }
        }
        (named, called)
    }

    /// Analyses the functions named in `pre!`/`post!`, by a path or as the function item a callable
    /// parameter is, resolved as the translation resolves them (`annot_fn`'s `fn_def_contract`): under the owner's bounds, so that an impl applying
    /// whatever the owner's type parameters are, such as the reflexive `From`, is found at
    /// arguments naming them.
    fn analyze_named_fn_contracts(&mut self, named: Vec<(DefId, mir_ty::GenericArgsRef<'tcx>)>) {
        use mir_ty::TypeVisitableExt as _;

        let model_ty = self.ctx.def_ids().model_ty();
        let typing_env = analyze::predicate_typing_env(self.tcx, self.owner_fn_id, model_ty);
        let formula_env = analyze::const_param_typing_env(self.tcx, self.owner_fn_id);
        for (def_id, args) in named {
            // As the translation normalizes the types of a formula (`annot_fn`'s `expr_ty`), which
            // then finds the contract at the same arguments.
            let args = self
                .tcx
                .try_normalize_erasing_regions(formula_env, args)
                .unwrap_or(args);
            let Ok(Some(instance)) =
                mir_ty::Instance::try_resolve(self.tcx, typing_env, def_id, args)
            else {
                if args.has_param() {
                    // A trait-level spec, as a call at the type parameters takes.
                    let _ = self.ctx.def_ty_with_args(def_id, args, self.owner_fn_id);
                }
                continue;
            };
            // Each source is analyzed, whichever the clause reads.
            for (source, source_args) in self
                .ctx
                .named_contract_sources(def_id, args, instance, true)
            {
                if source != self.local_def_id.to_def_id() {
                    let _ = self
                        .ctx
                        .def_ty_with_args(source, source_args, self.owner_fn_id);
                }
            }
        }
    }

    /// The predicate or logic function with a Rust body that a call of `def_id` at `args`
    /// resolves to, with its arguments.
    fn formula_fn_called(
        &self,
        def_id: DefId,
        args: mir_ty::GenericArgsRef<'tcx>,
    ) -> Option<(LocalDefId, mir_ty::GenericArgsRef<'tcx>)> {
        let instance = self
            .ctx
            .resolve_formula_fn(def_id, args, self.owner_fn_id)?;
        let local = instance.def_id().as_local()?;
        self.ctx
            .is_formula_fn(local)
            .then_some((local, instance.args))
    }

    // Note that we do not expect predicate variables to be generated here
    // when type params are still present in the type. Callers should ensure either
    // - type params are fully instantiated, or
    // - the function is fully annotated
    pub fn expected_ty(&mut self) -> rty::RefinedType {
        let sig = self
            .ctx
            .fn_sig_with_body(self.local_def_id.to_def_id(), &self.body);

        // Formula translation for `pre!(f(..))`/`post!(f(..), result)` is read-only. If a callable
        // parameter resolves to a deferred closure/function def, force its analysis here so the
        // translator can later find the cached contract.
        self.precompute_callable_param_contracts(&sig);
        self.precompute_named_fn_contracts();

        let mut require_annot =
            self.ctx
                .extract_require_annot(self.local_def_id, self.generic_args, self.owner_fn_id);
        let mut ensure_annot =
            self.ctx
                .extract_ensure_annot(self.local_def_id, self.generic_args, self.owner_fn_id);

        // An unreachable impl method has a contract of its own, an error where the trait writes one
        // too (`check_impl_contracts` in [`analyze::crate_`]).
        let own_contract = self.is_taken_as_unreachable();
        if let Some((trait_item_id, trait_item_args)) = self
            .local_trait_item_id()
            .zip(self.trait_item_args())
            .filter(|_| !own_contract)
        {
            tracing::info!("trait item found: {:?}", trait_item_id);
            let trait_require_annot =
                self.ctx
                    .extract_require_annot(trait_item_id, trait_item_args, self.owner_fn_id);
            let trait_ensure_annot =
                self.ctx
                    .extract_ensure_annot(trait_item_id, trait_item_args, self.owner_fn_id);

            assert!(require_annot.is_none() || trait_require_annot.is_none());
            require_annot = require_annot.or(trait_require_annot);

            assert!(ensure_annot.is_none() || trait_ensure_annot.is_none());
            ensure_annot = ensure_annot.or(trait_ensure_annot);
        }

        let refinement_annots = self.ctx.extract_refinement_annots(
            self.local_def_id,
            self.generic_args,
            self.owner_fn_id,
        );
        let annotations = self.ctx.contract_annotations(
            require_annot.as_ref().map(|(def_id, _)| *def_id),
            ensure_annot.as_ref().map(|(def_id, _)| *def_id),
            refinement_annots
                .iter()
                .map(|(position, def_id, _)| (position.clone(), *def_id)),
        );
        let annotated = if self.is_annotated_as_extern_spec_fn() {
            self.extern_spec_fn_target_def_id()
        } else {
            self.local_def_id.to_def_id()
        };
        self.ctx.record_contract_annotations(annotated, annotations);
        let mut require_annot = require_annot.map(|(_, formula)| formula);
        let mut ensure_annot = ensure_annot.map(|(_, formula)| formula);

        // `#[thrust::unreachable]` is a whole contract, as `#[thrust::callable]` is.
        if self.is_annotated_as_unreachable()
            && (require_annot.is_some()
                || ensure_annot.is_some()
                || self.is_annotated_as_callable())
        {
            self.tcx.dcx().span_fatal(
                self.tcx.def_span(self.local_def_id),
                UNREACHABLE_WITH_CONTRACT_ERROR,
            );
        }
        if self.is_annotated_as_callable() {
            if require_annot.is_some() || ensure_annot.is_some() {
                self.fatal_callable_with_contract();
            }
            require_annot = Some(chc::Formula::top());
            ensure_annot = Some(chc::Formula::top());
        }
        if self.is_taken_as_unreachable() {
            assert!(require_annot.is_none() && ensure_annot.is_none());
            require_annot = Some(chc::Formula::bottom());
            ensure_annot = Some(chc::Formula::top());
        }
        if self.is_crate_destructor() {
            require_annot = Some(chc::Formula::top());
        }

        // A trait contract inferred from the default body is not this impl's: the impl's is
        // inferred from its own body.
        let trait_contract_written = self
            .tcx
            .opt_associated_item(self.local_def_id.to_def_id())
            .and_then(|item| item.trait_item_def_id)
            .is_none_or(|trait_item| self.ctx.trait_method_contract_written(trait_item));
        let trait_item_ty = if trait_contract_written {
            self.trait_item_ty()
        } else {
            None
        };
        let is_fully_annotated = self.is_fully_annotated();
        let is_callable = self.is_annotated_as_callable();

        let refines_param = |position: &rty::TypePosition| {
            matches!(
                position.steps().first(),
                Some(rty::TypePositionStep::Param(_))
            )
        };
        let written = WrittenParts {
            requires: require_annot.is_some()
                || refinement_annots.iter().any(|(at, ..)| refines_param(at)),
            ensures: ensure_annot.is_some()
                || refinement_annots.iter().any(|(at, ..)| !refines_param(at)),
        };

        let mut builder = self.type_builder.for_function_template(&mut self.ctx, sig);
        if let Some(require) = require_annot {
            let formula = require.map_var(|idx| {
                if idx.index() == sig.inputs().len() - 1 {
                    rty::RefinedTypeVar::Value
                } else {
                    rty::RefinedTypeVar::Free(idx)
                }
            });
            builder.param_refinement(formula.into());
        }
        if let Some(ensure) = ensure_annot {
            builder.ret_refinement(ensure.into());
        }
        for (position, _, refinement) in refinement_annots {
            builder.refinement_at(&position, refinement);
        }

        // A call resolved to the method takes the trait's contract, so `callable` does not weaken
        // what its body is checked against.
        if !is_fully_annotated || is_callable {
            if let Some(trait_item_ty) = trait_item_ty {
                return trait_item_ty;
            }
        }
        let mut fn_ty = builder.build();
        self.require_ghost_const_premises(sig, &mut fn_ty);
        self.conjoin_fn_mut_hist_inv(&mut fn_ty);
        self.conjoin_type_invariants(sig, &mut fn_ty);
        self.conjoin_guard_invariants(sig, annotated, written, &mut fn_ty);
        rty::RefinedType::unrefined(fn_ty.into())
    }

    /// Requires of each ghost const argument ([`analyze::ghost_const`]), the last parameters of
    /// `sig`, to be in the range of its type, which the value of a call's const argument is and a
    /// caller's own ghost argument is by this requirement; and, of an extern spec's, to be as its
    /// call of the target has it ([`analyze::ghost_const::GhostTie`]), as the spec of a type
    /// fixed by its call holds only there.
    fn require_ghost_const_premises(
        &self,
        sig: mir_ty::FnSig<'tcx>,
        fn_ty: &mut rty::FunctionType,
    ) {
        let ghosts = analyze::ghost_const::ghost_consts(self.ctx, self.local_def_id.to_def_id());
        let first = sig.inputs().len() - ghosts.len();
        for (offset, ghost) in ghosts.iter().enumerate() {
            let value = chc::Term::var(rty::RefinedTypeVar::Value);
            let mut premises = Vec::new();
            if ghost.ty.is_integral() {
                premises.push(
                    analyze::basic_block::int_term_in_range(self.tcx, value.clone(), ghost.ty)
                        .equal_to(chc::Term::bool(true)),
                );
            }
            match ghost.tie {
                analyze::ghost_const::GhostTie::Free => {}
                analyze::ghost_const::GhostTie::SameAs(position) => {
                    let other = rty::FunctionParamIdx::from_usize(first + position);
                    premises.push(value.equal_to(chc::Term::var(rty::RefinedTypeVar::Free(other))));
                }
                analyze::ghost_const::GhostTie::Fixed(ct) => {
                    let fixed = analyze::ghost_const::const_value_term(self.tcx, ghost.ty, ct)
                        .unwrap_or_else(|| {
                            self.tcx.dcx().fatal(
                                "an extern spec passes a const parameter of its target as \
                                 something other than a value or its own parameter",
                            )
                        });
                    premises.push(value.equal_to(fixed));
                }
            }
            let idx = rty::FunctionParamIdx::from_usize(first + offset);
            for premise in premises {
                fn_ty.params[idx].extend_refinement(premise.into());
            }
        }
    }

    /// Conjoins the type invariants of the parameters and the result to the contract, as
    /// Creusot's `Invariant` does (`creusot/src/backend/ty_inv.rs`, `sig_add_type_invariant_spec`):
    /// a parameter of a type `T` with an `Invariant` impl in std.rs's sense, or a `&T` or
    /// `&mut T` to one, requires `T::invariant` of its value (the current value of a reference);
    /// a `&mut T` parameter also ensures it of its final value, unless the borrow may outlive the
    /// call (`borrow_may_escape`); a result of such a type, or a reference to one, ensures it of
    /// its (current) value. Since the invariant becomes a
    /// conjunct of the contract, the body is checked against it at its exits and every caller
    /// proves it at the call, as for a written `requires`/`ensures`; a function's body may break
    /// it between those points. Unlike Creusot, Thrust does not check the invariant where a
    /// borrow is resolved, so it is ensured of a final value only where the callee resolves the
    /// borrow: not of a returned `&mut`, nor of a `&mut` parameter whose region the signature
    /// names elsewhere, whose final value the caller may set. `#[thrust::open_inv]` on a parameter and `#[thrust::open_inv_result]` on the
    /// function leave theirs out. Closures, lemmas, laws and destructors (which take no
    /// precondition, D57) get none, and a type parameter, whose
    /// `Invariant` impl does not resolve, has none.
    fn conjoin_type_invariants(&mut self, sig: mir_ty::FnSig<'tcx>, fn_ty: &mut rty::FunctionType) {
        let (requires, ensures) = self.type_invariant_conjuncts(sig);
        for (idx, formula) in requires {
            fn_ty.params[idx].extend_refinement(formula);
        }
        for formula in ensures {
            fn_ty.ret.extend_refinement(formula);
        }
    }

    /// Conjoins the invariants of the `MutexGuard`s that the signature of this contract, that of
    /// `annotated`, does not show to the parts of the contract that are `written`
    /// ([`analyze::mutex`]). A destructor, which takes no written precondition, requires those of
    /// all its guards: whoever drops the value has let go of it. So does a function that Thrust
    /// does not analyze, whatever its signature shows, except the specifications Thrust ships and a
    /// trusted function without generic parameters, whose author states what its body needs. The
    /// contract of a function of another crate is not extended at its exit: nothing would check it.
    fn conjoin_guard_invariants(
        &self,
        sig: mir_ty::FnSig<'tcx>,
        annotated: DefId,
        written: WrittenParts,
        fn_ty: &mut rty::FunctionType,
    ) {
        if !self.ctx.crate_locks_mutexes() || self.tcx.is_closure_like(annotated) {
            return;
        }
        let contract = self.contract_signature();
        let takes_no_contract = self.is_crate_destructor();
        let hidden = |position| {
            takes_no_contract || self.ctx.hides_guard(contract, self.owner_fn_id, position)
        };
        let (inputs, output) = (sig.inputs(), sig.output());
        let of_crate = annotated
            .as_local()
            .is_some_and(|local| !analyze::is_injected_std(self.tcx, local));
        let trusted =
            self.ctx.is_trusted_body(annotated) || analyze::is_trusted(self.tcx, annotated);
        let analyzed = of_crate && !trusted;
        let is_generic = self
            .tcx
            .generics_of(annotated)
            .requires_monomorphization(self.tcx);
        let vouched_for = self.is_injected_std() || (of_crate && trusted && !is_generic);
        let requires_every_guard = !analyzed && !vouched_for;
        if !analyzed
            && (0..inputs.len()).any(|idx| hidden(analyze::mutex::SignaturePosition::Param(idx)))
        {
            self.ctx
                .reject_leaked_guard(annotated, inputs, output, self.owner_fn_id);
        }
        if written.requires {
            let last = rty::FunctionParamIdx::from_usize(inputs.len().saturating_sub(1));
            let covers = |position| requires_every_guard || hidden(position);
            let kept = self
                .ctx
                .guards_kept_at_entry(&self.type_builder, inputs, covers);
            for invariant in kept {
                fn_ty.params[last].extend_refinement(invariant);
            }
        }
        if written.ensures && of_crate {
            let kept = self
                .ctx
                .guards_kept_at_exit(&self.type_builder, inputs, output, hidden);
            for invariant in kept {
                fn_ty.ret.extend_refinement(invariant);
            }
        }
    }

    /// The signature the contract of this def is written for: the trait's for a method of an
    /// impl of the crate, whose contract, which may be an extern spec, refines the trait's.
    fn contract_signature(&self) -> analyze::mutex::ContractSignature<'tcx> {
        let own = self.local_def_id.to_def_id();
        let (method, args) = match self.owner_fn_id_args {
            Some(target_args) => (
                self.extern_spec_fn_target_def_id(),
                mir_ty::EarlyBinder::bind(target_args).instantiate(self.tcx, self.generic_args),
            ),
            None => (own, self.generic_args),
        };
        let trait_method = method
            .as_local()
            .and_then(|method| self.tcx.opt_associated_item(method.to_def_id()))
            .and_then(|item| item.trait_item_def_id)
            .zip(analyze::trait_item_args(
                self.tcx,
                method,
                args,
                self.owner_fn_id,
            ));
        let (def_id, generic_args) = trait_method.unwrap_or((own, self.generic_args));
        analyze::mutex::ContractSignature {
            def_id,
            generic_args,
        }
    }

    /// The type invariants this def's contract requires of its parameters
    /// ([`Self::conjoin_type_invariants`]), each with the parameter whose refinement it extends:
    /// what a written `requires(true)` gives the body besides `true`.
    pub fn required_type_invariants(
        &self,
    ) -> Vec<(
        rty::FunctionParamIdx,
        rty::Refinement<rty::FunctionParamIdx>,
    )> {
        let sig = self
            .ctx
            .fn_sig_with_body(self.local_def_id.to_def_id(), &self.body);
        self.type_invariant_conjuncts(sig).0
    }

    /// The conjuncts [`Self::conjoin_type_invariants`] adds: those the parameters' refinements
    /// require, each with the parameter it refines (the last one, which may name the others), and
    /// those the result's ensures.
    #[allow(clippy::type_complexity)]
    fn type_invariant_conjuncts(
        &self,
        sig: mir_ty::FnSig<'tcx>,
    ) -> (
        Vec<(
            rty::FunctionParamIdx,
            rty::Refinement<rty::FunctionParamIdx>,
        )>,
        Vec<rty::Refinement<rty::FunctionParamIdx>>,
    ) {
        let last = sig.inputs().len().wrapping_sub(1);
        let mut requires = Vec::new();
        let mut ensures = Vec::new();
        for site in self.type_invariant_sites(sig) {
            let Some(pred) = self.type_invariant_pred(site.ty) else {
                continue;
            };
            let term = match site.position {
                InvariantPosition::Param(idx) => {
                    let param_idx = rty::FunctionParamIdx::from_usize(idx);
                    let at_entry = if idx == last {
                        chc::Term::var(rty::RefinedTypeVar::Value)
                    } else {
                        chc::Term::var(rty::RefinedTypeVar::Free(param_idx))
                    };
                    match site.place {
                        InvariantPlace::Value => at_entry,
                        InvariantPlace::Current => at_entry.box_current(),
                        InvariantPlace::MutCurrent => at_entry.mut_current(),
                        InvariantPlace::MutFinal => {
                            chc::Term::var(rty::RefinedTypeVar::Free(param_idx)).mut_final()
                        }
                    }
                }
                InvariantPosition::Result => {
                    let result = chc::Term::var(rty::RefinedTypeVar::Value);
                    match site.place {
                        InvariantPlace::Value => result,
                        InvariantPlace::Current => result.box_current(),
                        InvariantPlace::MutCurrent => result.mut_current(),
                        InvariantPlace::MutFinal => unreachable!("a result is not resolved"),
                    }
                }
            };
            let atom = type_invariant_atom(&pred, term);
            if site.is_required() {
                requires.push((rty::FunctionParamIdx::from_usize(last), atom.into()));
            } else {
                ensures.push(atom.into());
            }
        }
        (requires, ensures)
    }

    /// Whether the contract this def gives at its generic arguments ensures the type invariant of
    /// the final value of its `&mut` parameter `idx`: whether [`Self::type_invariant_sites`] has
    /// that place.
    pub fn ensures_final_invariant(&self, idx: usize) -> bool {
        let sig = self
            .ctx
            .fn_sig_with_body(self.local_def_id.to_def_id(), &self.body);
        self.type_invariant_sites(sig).iter().any(|site| {
            matches!(site.position, InvariantPosition::Param(i) if i == idx)
                && matches!(site.place, InvariantPlace::MutFinal)
        })
    }

    /// Where the contract has a type's invariant (see [`Self::conjoin_type_invariants`]), at the
    /// types of `sig`.
    fn type_invariant_sites(&self, sig: mir_ty::FnSig<'tcx>) -> Vec<InvariantSite<'tcx>> {
        if self.ctx.def_ids.type_invariant().is_none()
            || self.tcx.is_closure_like(self.local_def_id.to_def_id())
            || self.has_attr(&analyze::annot::lemma_path())
            || self.has_attr(&analyze::annot::law_path())
            || self.is_crate_destructor()
        {
            return Vec::new();
        }
        let open_params = self.open_inv_params(sig.inputs().len());
        let mut sites = Vec::new();
        for (idx, ty) in sig.inputs().iter().enumerate() {
            if open_params.contains(&idx) {
                continue;
            }
            let position = InvariantPosition::Param(idx);
            match ty.kind() {
                mir_ty::TyKind::Ref(_, inner, mir_ty::Mutability::Mut) => {
                    sites.push(InvariantSite::new(
                        *inner,
                        position,
                        InvariantPlace::MutCurrent,
                    ));
                    if !borrow_may_escape(self.tcx, self.local_def_id.to_def_id(), idx) {
                        sites.push(InvariantSite::new(
                            *inner,
                            position,
                            InvariantPlace::MutFinal,
                        ));
                    }
                }
                mir_ty::TyKind::Ref(_, inner, mir_ty::Mutability::Not) => {
                    sites.push(InvariantSite::new(
                        *inner,
                        position,
                        InvariantPlace::Current,
                    ));
                }
                _ => sites.push(InvariantSite::new(*ty, position, InvariantPlace::Value)),
            }
        }
        if !self.has_attr(&analyze::annot::open_inv_result_path()) {
            let ret = sig.output();
            let (ty, place) = match ret.kind() {
                mir_ty::TyKind::Ref(_, inner, mir_ty::Mutability::Mut) => {
                    (*inner, InvariantPlace::MutCurrent)
                }
                mir_ty::TyKind::Ref(_, inner, mir_ty::Mutability::Not) => {
                    (*inner, InvariantPlace::Current)
                }
                _ => (ret, InvariantPlace::Value),
            };
            sites.push(InvariantSite::new(ty, InvariantPosition::Result, place));
        }
        sites
            .into_iter()
            .filter(|site| {
                self.ctx
                    .type_invariant_instance(site.ty, self.owner_fn_id)
                    .is_some()
            })
            .collect()
    }

    /// A type whose invariant this def's contract at its generic arguments requires (`Some(_,
    /// true)`) or ensures (`Some(_, false)`), the first one found of the kind asked for.
    pub fn invariant_in_contract(&self, required: bool) -> Option<mir_ty::Ty<'tcx>> {
        let sig = self
            .ctx
            .fn_sig_with_body(self.local_def_id.to_def_id(), &self.body);
        self.type_invariant_sites(sig)
            .into_iter()
            .find(|site| site.is_required() == required)
            .map(|site| site.ty)
    }

    /// A type whose invariant the contract at its generic arguments ensures at a position whose
    /// type in the def's own signature mentions a type parameter. At a position with a concrete
    /// type the contract carries the invariant over type parameters as well.
    pub fn invariant_promised_over_parameters(&self) -> Option<mir_ty::Ty<'tcx>> {
        use mir_ty::TypeVisitableExt as _;
        let def_id = self.local_def_id.to_def_id();
        let sig = self.ctx.fn_sig_with_body(def_id, &self.body);
        let own_sig = self.ctx.fn_sig(def_id);
        self.type_invariant_sites(sig)
            .into_iter()
            .filter(|site| !site.is_required())
            .find(|site| {
                let own_ty = match site.position {
                    InvariantPosition::Param(idx) => own_sig.inputs()[idx],
                    InvariantPosition::Result => own_sig.output(),
                };
                let own_ty = match own_ty.kind() {
                    mir_ty::TyKind::Ref(_, inner, _) => *inner,
                    _ => own_ty,
                };
                own_ty.has_param()
            })
            .map(|site| site.ty)
    }

    /// The predicate `T::invariant` of std.rs's `Invariant` at `ty`, when its impl resolves in the
    /// owner's environment.
    fn type_invariant_pred(&self, ty: mir_ty::Ty<'tcx>) -> Option<chc::Pred> {
        let instance = self.ctx.type_invariant_instance(ty, self.owner_fn_id)?;
        Some(
            self.ctx
                .predicate_with_args(instance.def_id(), instance.args, self.owner_fn_id)
                .into(),
        )
    }

    /// The indices of the parameters marked `#[thrust::open_inv]`, of the `arity` parameters of
    /// the contract. The spec `requires`/`ensures` generate for a function has its parameters, so
    /// an index of either is the contract's; a def with another number of parameters cannot mark
    /// one.
    fn open_inv_params(&self, arity: usize) -> HashSet<usize> {
        let path = analyze::annot::open_inv_path();
        let mut open = HashSet::new();
        for local_def_id in self.attributed_defs() {
            let Some(body) = self.tcx.hir_maybe_body_owned_by(local_def_id) else {
                continue;
            };
            for (idx, param) in body.params.iter().enumerate() {
                if !self
                    .tcx
                    .hir_attrs(param.hir_id)
                    .iter()
                    .any(|attr| attr.path_matches(&path))
                {
                    continue;
                }
                if body.params.len() != arity {
                    self.tcx.dcx().span_fatal(
                        param.span,
                        "`#[thrust::open_inv]` on a function whose extern spec has other parameters",
                    );
                }
                open.insert(idx);
            }
        }
        open
    }

    /// The defs whose attributes apply to this def's contract: the def, and the local function
    /// an extern spec specifies (the one `requires`/`ensures` generate for a local function).
    fn attributed_defs(&self) -> Vec<LocalDefId> {
        let mut defs = vec![self.local_def_id];
        if self.is_annotated_as_extern_spec_fn() {
            if let Some(target) = self.extern_spec_fn_target_def_id().as_local() {
                defs.push(target);
            }
        }
        defs
    }

    fn has_attr(&self, path: &[rustc_span::Symbol]) -> bool {
        self.attributed_defs()
            .into_iter()
            .any(|def| analyze::annot::has_thrust_attr(self.tcx, def.to_def_id(), path))
    }

    /// Conjoins to an `FnMut` closure's postcondition that the call keeps the closure's state
    /// related by `hist_inv!` (each `&mut` capture keeps its prophecy, each `&` capture its value),
    /// as Creusot's `postcondition_mut` of a closure includes `hist_inv(self, ^self)`. The body
    /// is checked against it but for the conjuncts of the `&` captures
    /// ([`Self::contract_checked_by_body`]), and it makes the law that each call's postcondition
    /// implies `hist_inv!` hold of every such closure's contract.
    fn conjoin_fn_mut_hist_inv(&self, fn_ty: &mut rty::FunctionType) {
        let Some((closure_ty, upvars_sort, receiver)) = self.fn_mut_receiver(fn_ty) else {
            return;
        };
        let formula = self.ctx.closure_hist_inv_definition(
            closure_ty,
            &upvars_sort,
            receiver.clone().mut_current(),
            receiver.mut_final(),
        );
        if analyze::closure_hist_inv::checked_at_own_parameters(
            self.tcx,
            closure_ty,
            self.owner_fn_id,
        ) {
            self.ctx
                .record_by_value_hist_inv_checked(closure_ty, &upvars_sort);
        }
        if formula.is_top() {
            return;
        }
        fn_ty.ret.extend_refinement(formula.into());
    }

    /// The contract the body is checked against: `expected`, but at an `FnMut` closure without
    /// the conjuncts of its postcondition that the closure's `&` captures keep their values
    /// ([`analyze::closure_hist_inv::shared_captures_kept`]), which hold of every state the body
    /// returns in. Callers still assume them.
    fn contract_checked_by_body(&self, expected: &rty::RefinedType) -> rty::RefinedType {
        let mut fn_ty = expected.ty.as_function().unwrap().clone();
        let Some((closure_ty, upvars_sort, receiver)) = self.fn_mut_receiver(&fn_ty) else {
            return expected.clone();
        };
        let kept = analyze::closure_hist_inv::shared_captures_kept(
            self.tcx,
            closure_ty,
            &upvars_sort,
            receiver.clone().mut_current(),
            receiver.mut_final(),
        );
        fn_ty.ret.refinement.body.formula.remove_conjuncts(&kept);
        rty::RefinedType::new(fn_ty.into(), expected.refinement.clone())
    }

    /// The closure type of this def, at the arguments the body is analyzed at, the sort of its
    /// upvars and the receiver of `fn_ty`, when the def is an `FnMut` closure whose receiver in
    /// `fn_ty` is a `&mut`. The closure is taken at those arguments so that at an instance the
    /// relation `hist_inv!` stands for is the one of the closure there, over the sorts of its
    /// receiver there.
    fn fn_mut_receiver(
        &self,
        fn_ty: &rty::FunctionType,
    ) -> Option<(
        mir_ty::Ty<'tcx>,
        chc::Sort,
        chc::Term<rty::RefinedTypeVar<rty::FunctionParamIdx>>,
    )> {
        if !self.tcx.is_closure_like(self.local_def_id.to_def_id()) {
            return None;
        }
        let closure_ty = self
            .tcx
            .type_of(self.local_def_id)
            .instantiate(self.tcx, self.generic_args);
        let mir_ty::TyKind::Closure(_, args) = closure_ty.kind() else {
            return None;
        };
        if args.as_closure().kind() != mir_ty::ClosureKind::FnMut {
            return None;
        }
        let receiver = &fn_ty.params[rty::FunctionParamIdx::from_usize(0)].ty;
        if receiver.as_pointer().map(|ty| ty.kind) != Some(rty::PointerKind::Ref(rty::RefKind::Mut))
        {
            return None;
        }
        let receiver_sort = receiver.to_sort();
        let upvars_sort = receiver_sort.clone().deref();
        // A parameter of a singleton sort, such as the receiver of a closure whose captures hold
        // only closures without captures, is not a clause variable; its one value stands for it.
        let receiver = if receiver_sort.is_singleton() {
            chc::Term::default_for(&receiver_sort)
        } else {
            chc::Term::var(rty::RefinedTypeVar::Free(
                rty::FunctionParamIdx::from_usize(0),
            ))
        };
        Some((closure_ty, upvars_sort, receiver))
    }

    /// Extract the target DefId from `#[thrust::extern_spec_fn]` function.
    ///
    /// The target is identified as the tail call expression (last expression without
    /// semicolon) in the function body block.
    pub fn extern_spec_fn_target_def_id(&self) -> DefId {
        extern_spec_fn_target_def_id_impl(&self.tcx, &self.local_def_id, &self.body).0
    }

    fn is_mut_param(&self, param_idx: rty::FunctionParamIdx) -> bool {
        let param_local = analyze::local_of_function_param(param_idx);
        self.body.local_decls[param_local].mutability.is_mut()
    }

    fn extract_elaborated_deref(
        &self,
        stmt: &mir::Statement<'tcx>,
    ) -> Option<(Local, mir::Place<'tcx>)> {
        let mir::StatementKind::Assign(assign) = &stmt.kind else {
            return None;
        };
        let (lhs, rvalue) = &**assign;
        if !lhs.projection.as_ref().is_empty() {
            return None;
        }
        let lhs_local = lhs.local;

        if let mir::Rvalue::CopyForDeref(place) = &rvalue {
            return Some((lhs_local, *place));
        }
        // Optimizations turn the `deref_copy` of a `Box` into a `copy` to a temporary.
        if let mir::Rvalue::Use(mir::Operand::Copy(place)) = &rvalue {
            if place.ty(&self.body.local_decls, self.tcx).ty.is_box() && !self.is_named(lhs_local) {
                return Some((lhs_local, *place));
            }
        }

        let unique_did = self.ctx.def_ids.unique()?;
        let nonnull_did = self.ctx.def_ids.nonnull()?;

        use mir::ProjectionElem::Field;
        use rustc_abi::FieldIdx;
        const ZERO_FIELD: FieldIdx = FieldIdx::from_u32(0);

        // Box deref pattern: `(_box.0.0 as *const T) Transmute`
        //   projection = [..., Field(0, Unique<T>), Field(0, NonNull<T>)], transmuted to *const T
        let mir::Rvalue::Cast(mir::CastKind::Transmute, mir::Operand::Copy(place), cast_ty) =
            &rvalue
        else {
            return None;
        };
        if !matches!(cast_ty.kind(), mir_ty::TyKind::RawPtr(_, mutbl) if mutbl.is_not()) {
            return None;
        }
        let Some((rest, [Field(ZERO_FIELD, ty0), Field(ZERO_FIELD, ty1)])) =
            place.projection.as_slice().split_last_chunk::<2>()
        else {
            return None;
        };
        let rest_place = mir::Place {
            local: place.local,
            projection: self.tcx.mk_place_elems(rest),
        };
        let local_ty = rest_place.ty(&self.body.local_decls, self.tcx).ty;
        if !local_ty.is_box() {
            return None;
        }
        let inner_ty = local_ty.boxed_ty()?;
        if !matches!(ty0.kind(), mir_ty::TyKind::Adt(def, args)
            if def.did() == unique_did && args.type_at(0) == inner_ty)
        {
            return None;
        }
        if !matches!(ty1.kind(), mir_ty::TyKind::Adt(def, args)
            if def.did() == nonnull_did && args.type_at(0) == inner_ty)
        {
            return None;
        }
        Some((lhs_local, rest_place))
    }

    /// Whether `local` holds a user variable, which optimized MIR records only in its debug info.
    fn is_named(&self, local: Local) -> bool {
        self.body.var_debug_info.iter().any(|info| {
            matches!(info.value, mir::VarDebugInfoContents::Place(place) if place.local == local)
        })
    }

    /// Replaces each temporary that copies a pointer for a deref (`CopyForDeref`, the `copy` of a
    /// `Box` optimizations make of one, and the transmuted pointer of a `Box`) with the place it
    /// copies, unless that place may change
    /// between the copy and a use of the temporary. Optimizations make that possible: a
    /// reborrow `q = &mut *_k` becomes `q = copy _k` and `q` is merged into `_k`. A formula
    /// that names the variable a temporary holds (`let k: &T = c;` of a capture `c`) uses it
    /// at its marker, so the variable is read at the place only where the place holds the
    /// copied value there, and at the kept temporary otherwise.
    fn unelaborate_derefs(&mut self) {
        let original = self.body.clone();
        let replaced = self.replace_deref_temps(&HashSet::new());
        let kept = self.deref_temps_read_after_change(&original, &replaced);
        if kept.is_empty() {
            return;
        }
        self.body = original;
        self.replace_deref_temps(&kept);
    }

    /// Replaces the deref temporaries other than `kept`, each kept one becoming a copy of its
    /// place, and returns the replaced ones with their definitions and places.
    fn replace_deref_temps(
        &mut self,
        kept: &HashSet<Local>,
    ) -> Vec<(Local, mir::Location, mir::Place<'tcx>)> {
        let mut replaced = Vec::new();
        let mut v = analyze::ReplacePlacesVisitor::new(self.tcx);
        for (block, data) in self.body.basic_blocks.clone().iter_enumerated() {
            for (idx, _stmt) in data.statements.iter().enumerate() {
                let stmt =
                    &mut self.body.basic_blocks.as_mut().as_mut_slice()[block].statements[idx];
                v.visit_statement(stmt);
                let stmt = stmt.clone();
                let Some((dest_local, place)) = self.extract_elaborated_deref(&stmt) else {
                    continue;
                };
                // `return` reads the return place without naming it, so no use is left to
                // carry the place it would be replaced with.
                let kind = if kept.contains(&dest_local) || dest_local == mir::RETURN_PLACE {
                    kept_deref_temp(&stmt, dest_local, place)
                } else {
                    v.add_replacement(dest_local.into(), place);
                    let def = mir::Location {
                        block,
                        statement_index: idx,
                    };
                    replaced.push((dest_local, def, place));
                    mir::StatementKind::Nop
                };
                self.body.basic_blocks.as_mut().as_mut_slice()[block].statements[idx].kind = kind;
            }
            if let Some(tmnt) =
                &mut self.body.basic_blocks.as_mut().as_mut_slice()[block].terminator
            {
                v.visit_terminator(tmnt);
            }
        }
        for info in &mut self.body.var_debug_info {
            mir::visit::MutVisitor::visit_var_debug_info(&mut v, info);
        }
        replaced
    }

    /// The deref temporaries of `replaced` whose place, or an index local it is read at, may be
    /// written, in `self.body` where every one is replaced, between the copy and a use: a use of
    /// `original`'s temporary, or a use of a temporary copied through it.
    fn deref_temps_read_after_change(
        &self,
        original: &Body<'tcx>,
        replaced: &[(Local, mir::Location, mir::Place<'tcx>)],
    ) -> HashSet<Local> {
        let mut uses = local_mentions(original);
        let formula_reads = self.formula_name_reads(original);
        for (local, loc, _) in &formula_reads {
            uses.entry(*local).or_default().push(*loc);
        }
        let mut defs: HashMap<Local, Vec<mir::Location>> = HashMap::new();
        for (temp, def, _) in replaced {
            defs.entry(*temp).or_default().push(*def);
        }
        for (temp, def, _) in replaced {
            uses.entry(*temp).or_default().retain(|loc| loc != def);
        }
        let uses = with_uses_through_copies(uses, replaced);
        let mentions = local_mentions(&self.body);
        let mut kept = HashSet::new();
        for (temp, def, place) in replaced {
            if defs[temp].len() != 1
                || self.has_unknown_aliases(place)
                || self.changed_before_use(place, *def, &uses[temp], &mentions)
            {
                kept.insert(*temp);
            }
        }
        kept
    }

    /// Whether `place`, or an index local it is read at, may be written between `def` and a use
    /// in `uses` ([`Self::written_before_use`]).
    fn changed_before_use(
        &self,
        place: &mir::Place<'tcx>,
        def: mir::Location,
        uses: &[mir::Location],
        mentions: &HashMap<Local, Vec<mir::Location>>,
    ) -> bool {
        let index_locals = place.projection.iter().filter_map(|elem| match elem {
            mir::ProjectionElem::Index(local) => Some(mir::Place::from(local)),
            _ => None,
        });
        std::iter::once(*place)
            .chain(index_locals)
            .any(|read| self.written_before_use(&read, def, uses, mentions))
    }

    /// The local each name of a formula over live variables resolves to in `body`, with the
    /// location of the formula's marker call, which reads the variable there, and the name
    /// ([`Self::body_with_ghost_reads`]).
    fn formula_name_reads(
        &self,
        body: &Body<'tcx>,
    ) -> Vec<(Local, mir::Location, rustc_span::Symbol)> {
        let mut reads = Vec::new();
        for (block, data) in body.basic_blocks.iter_enumerated() {
            let terminator = data.terminator();
            let mir::TerminatorKind::Call { func, args, .. } = &terminator.kind else {
                continue;
            };
            let Some((formula_def_id, _, first_named_param)) = self.formula_read_call(func, args)
            else {
                continue;
            };
            let location = body.terminator_loc(block);
            let named = analyze::basic_block::places_named(
                self.tcx,
                body,
                formula_def_id.to_def_id(),
                first_named_param,
                terminator.source_info.scope,
            );
            reads.extend(
                named
                    .into_iter()
                    .map(|(name, place)| (place.local, location, name.name)),
            );
        }
        reads
    }

    fn has_unknown_aliases(&self, place: &mir::Place<'tcx>) -> bool {
        place.iter_projections().any(|(base, elem)| {
            elem == mir::ProjectionElem::Deref
                && base.ty(&self.body.local_decls, self.tcx).ty.is_raw_ptr()
        })
    }

    /// Whether a use in `uses` can be reached without passing `def` from a change of `place`:
    /// a write, or a use of an alias that may write it.
    fn written_before_use(
        &self,
        place: &mir::Place<'tcx>,
        def: mir::Location,
        uses: &[mir::Location],
        mentions: &HashMap<Local, Vec<mir::Location>>,
    ) -> bool {
        let uses: HashSet<_> = uses.iter().copied().collect();
        let (mut changes, aliases) = self.changes_of(place);
        for local in self.alias_locals(&aliases, mentions) {
            changes.extend(mentions[&local].iter().copied());
        }
        changes.extend(aliases);
        self.reaches_any(&changes, def, &uses)
    }

    /// The locals assigned from the aliases made at `aliases`, and from those locals.
    fn alias_locals(
        &self,
        aliases: &[mir::Location],
        mentions: &HashMap<Local, Vec<mir::Location>>,
    ) -> HashSet<Local> {
        let mut pending: Vec<_> = aliases
            .iter()
            .filter_map(|loc| self.assigned_local(*loc))
            .collect();
        let mut locals = HashSet::new();
        while let Some(local) = pending.pop() {
            if !locals.insert(local) {
                continue;
            }
            let assigned = mentions[&local]
                .iter()
                .filter_map(|loc| self.assigned_local(*loc));
            pending.extend(assigned.filter(|assigned| *assigned != local));
        }
        locals
    }

    fn assigned_local(&self, loc: mir::Location) -> Option<Local> {
        let data = &self.body.basic_blocks[loc.block];
        let Some(stmt) = data.statements.get(loc.statement_index) else {
            let mir::TerminatorKind::Call { destination, .. } = &data.terminator().kind else {
                return None;
            };
            return Some(destination.local);
        };
        let mir::StatementKind::Assign(assign) = &stmt.kind else {
            return None;
        };
        Some(assign.0.local)
    }

    fn reaches_any(
        &self,
        from: &[mir::Location],
        barrier: mir::Location,
        targets: &HashSet<mir::Location>,
    ) -> bool {
        let mut stack: Vec<_> = from
            .iter()
            .flat_map(|loc| location_successors(&self.body, *loc))
            .collect();
        let mut seen = HashSet::new();
        while let Some(loc) = stack.pop() {
            if loc == barrier || !seen.insert(loc) {
                continue;
            }
            if targets.contains(&loc) {
                return true;
            }
            stack.extend(location_successors(&self.body, loc));
        }
        false
    }

    /// The locations that may change the value at `place`: writes to and moves out of a place
    /// it is read through, and the aliases of such a place that may write it, a mutable or raw
    /// borrow or a copy of a non-`Copy` value such as a `&mut` it is reached through.
    fn changes_of(&self, place: &mir::Place<'tcx>) -> (Vec<mir::Location>, Vec<mir::Location>) {
        use mir::visit::{MutatingUseContext, NonMutatingUseContext, PlaceContext};
        struct Visitor<'a, 'tcx> {
            analyzer: &'a Analyzer<'tcx, 'a>,
            place: &'a mir::Place<'tcx>,
            writes: Vec<mir::Location>,
            aliases: Vec<mir::Location>,
        }
        impl<'tcx> mir::visit::Visitor<'tcx> for Visitor<'_, 'tcx> {
            fn visit_place(
                &mut self,
                other: &mir::Place<'tcx>,
                context: PlaceContext,
                location: mir::Location,
            ) {
                if other.local != self.place.local
                    || !self.analyzer.changes_place(other, self.place)
                {
                    return;
                }
                match context {
                    PlaceContext::MutatingUse(
                        MutatingUseContext::Borrow | MutatingUseContext::RawBorrow,
                    )
                    | PlaceContext::NonMutatingUse(NonMutatingUseContext::RawBorrow) => {
                        self.aliases.push(location)
                    }
                    PlaceContext::NonMutatingUse(
                        NonMutatingUseContext::Copy | NonMutatingUseContext::Move,
                    ) if other.projection.len() < self.place.projection.len()
                        && !self.analyzer.is_copy(other) =>
                    {
                        self.aliases.push(location)
                    }
                    PlaceContext::MutatingUse(_)
                    | PlaceContext::NonMutatingUse(NonMutatingUseContext::Move) => {
                        self.writes.push(location)
                    }
                    _ => {}
                }
            }
        }
        let mut visitor = Visitor {
            analyzer: self,
            place,
            writes: Vec::new(),
            aliases: Vec::new(),
        };
        mir::visit::Visitor::visit_body(&mut visitor, &self.body);
        (visitor.writes, visitor.aliases)
    }

    /// Whether writing `written`, of the local of `place`, may change the value read at
    /// `place`: it does unless it is a disjoint field or is reached through a pointer `place`
    /// holds.
    fn changes_place(&self, written: &mir::Place<'tcx>, place: &mir::Place<'tcx>) -> bool {
        let common = written.projection.len().min(place.projection.len());
        for i in 0..common {
            let (ew, ep) = (written.projection[i], place.projection[i]);
            if ew == ep {
                continue;
            }
            let base = mir::PlaceRef {
                local: place.local,
                projection: &place.projection[..i],
            };
            let is_union = base.ty(&self.body.local_decls, self.tcx).ty.is_union();
            return match (ew, ep) {
                (mir::ProjectionElem::Field(fw, _), mir::ProjectionElem::Field(fp, _)) => {
                    fw == fp || is_union
                }
                _ => true,
            };
        }
        written.projection.get(common) != Some(&mir::ProjectionElem::Deref)
    }

    fn is_copy(&self, place: &mir::Place<'tcx>) -> bool {
        let ty = place.ty(&self.body.local_decls, self.tcx).ty;
        self.tcx
            .type_is_copy_modulo_regions(self.analysis_key().typing_env(self.tcx), ty)
    }

    fn mut_locals(
        &self,
        data: &mir::BasicBlockData<'tcx>,
        statement_index: usize,
    ) -> DenseBitSet<Local> {
        struct Visitor<'tcx, 'a> {
            tcx: TyCtxt<'tcx>,
            typing_env: mir_ty::TypingEnv<'tcx>,
            body: &'a Body<'tcx>,

            locals: DenseBitSet<Local>,
        }
        impl<'tcx> mir::visit::Visitor<'tcx> for Visitor<'tcx, '_> {
            fn visit_rvalue(&mut self, rvalue: &mir::Rvalue<'tcx>, location: mir::Location) {
                if let mir::Rvalue::Ref(_, mir::BorrowKind::Mut { .. }, place) = rvalue {
                    self.locals.insert(place.local);
                }
                self.super_rvalue(rvalue, location);
            }

            fn visit_operand(&mut self, operand: &mir::Operand<'tcx>, location: mir::Location) {
                // to be reborrowed; see analyze::basic_block::visitor. A `&mut`
                // field read out of an aggregate is `copy (_1.0)`, so match Copy
                // too to mark the base local. Reference only: `is_mutable_ptr()`
                // also covers `*mut`, which is Copy but never reborrowed.
                if let mir::Operand::Move(place) | mir::Operand::Copy(place) = operand {
                    if matches!(
                        place.ty(&self.body.local_decls, self.tcx).ty.kind(),
                        mir_ty::TyKind::Ref(_, _, m) if m.is_mut()
                    ) {
                        self.locals.insert(place.local);
                    }
                }
                self.super_operand(operand, location);
            }

            fn visit_terminator(
                &mut self,
                terminator: &mir::Terminator<'tcx>,
                location: mir::Location,
            ) {
                // a destructor of the crate is called with `&mut` of the dropped place; see
                // analyze::basic_block::Analyzer::call_destructors
                if let mir::TerminatorKind::Drop { place, .. } = &terminator.kind {
                    let ty = place.ty(&self.body.local_decls, self.tcx).ty;
                    if analyze::drop_runs_local_destructor(self.tcx, self.typing_env, ty) {
                        self.locals.insert(place.local);
                    }
                }
                // calling an FnMut closure, or a closure type parameter bounded by FnMut, via
                // FnOnce::call_once takes the contract of a call through &mut {closure}, so
                // RustCallVisitor mutably borrows the closure argument; see
                // analyze::basic_block::visitor
                if let mir::TerminatorKind::Call { func, args, .. } = &terminator.kind {
                    if let Some((def_id, generic_args)) = func.const_fn_def() {
                        let trait_did = self
                            .tcx
                            .opt_associated_item(def_id)
                            .and_then(|item| item.trait_container(self.tcx));
                        if trait_did.is_some() && trait_did == self.tcx.lang_items().fn_once_trait()
                        {
                            let kind = analyze::closure_contract_kind(
                                self.tcx,
                                self.typing_env.param_env,
                                generic_args.type_at(0),
                            );
                            if kind == Some(mir_ty::ClosureKind::FnMut) {
                                if let Some(place) = args[0].node.place() {
                                    self.locals.insert(place.local);
                                }
                            }
                        }
                    }
                }
                self.super_terminator(terminator, location);
            }

            fn visit_assign(
                &mut self,
                place: &mir::Place<'tcx>,
                rvalue: &mir::Rvalue<'tcx>,
                location: mir::Location,
            ) {
                self.locals.insert(place.local);
                self.super_assign(place, rvalue, location);
            }
        }

        let mut visitor = Visitor {
            tcx: self.tcx,
            typing_env: self.analysis_key().typing_env(self.tcx),
            body: &self.body,
            locals: DenseBitSet::new_empty(self.body.local_decls.len()),
        };
        let loc = mir::Location::START;
        use mir::visit::Visitor as _;
        if statement_index < data.statements.len() {
            visitor.visit_statement(&data.statements[statement_index], loc);
        } else if let Some(tmnt) = &data.terminator {
            visitor.visit_terminator(tmnt, loc);
        }
        visitor.locals
    }

    // XXX: In nightly-2024-09-08, `MaybeInitializedPlaces::switch_int_edge_effects`
    //      requires `SwitchInt` values to be in the same order as `AdtDef::discriminants`.
    //      Since optimizations can sometimes break this order, we normalize it beforehand.
    //
    // > thread 'rustc' panicked at /rustc/12b26c13fba25c9e1bc2fdf05f3c2dbb851c83de/compiler/rustc_mir_dataflow/src/impls/initialized.rs:431:18:
    // > Order of `AdtDef::discriminants` differed from `SwitchInt::values`
    fn normalize_switch_int_discriminant_order(&mut self) {
        let blocks = self.body.basic_blocks.as_mut().as_mut_slice();
        for block in blocks.iter_mut() {
            let Some(terminator) = &mut block.terminator else {
                continue;
            };
            let mir::TerminatorKind::SwitchInt { discr, targets } = &mut terminator.kind else {
                continue;
            };
            let Some(discr_place) = discr.place() else {
                continue;
            };

            let enum_adt = block.statements.iter().rev().find_map(|stmt| {
                let mir::StatementKind::Assign(assign) = &stmt.kind else {
                    return None;
                };
                let (lhs, mir::Rvalue::Discriminant(disc_place)) = assign.as_ref() else {
                    return None;
                };
                if *lhs != discr_place {
                    return None;
                }
                let ty = disc_place.ty(&self.body.local_decls, self.tcx).ty;
                if let mir_ty::TyKind::Adt(def, _) = ty.kind() {
                    Some(*def)
                } else {
                    None
                }
            });
            let Some(adt_def) = enum_adt else {
                continue;
            };

            let otherwise = targets.otherwise();
            let mut pairs: Vec<(u128, mir::BasicBlock)> = targets.iter().collect();
            let discriminant_order: Vec<u128> = adt_def
                .discriminants(self.tcx)
                .map(|(_, discr)| discr.val)
                .collect();
            pairs.sort_by_key(|(val, _)| {
                discriminant_order
                    .iter()
                    .position(|d| d == val)
                    .unwrap_or(usize::MAX)
            });
            *targets = mir::SwitchTargets::new(pairs.into_iter(), otherwise);
        }
    }

    /// The move paths of the body, gathered on a copy whose `CopyForDeref` destinations are
    /// marked as deref temporaries.
    fn move_data(&self) -> MoveData<'tcx> {
        let mut body = self.body.clone();
        struct Visitor {
            deref_temps: DenseBitSet<Local>,
        }
        impl<'tcx> mir::visit::Visitor<'tcx> for Visitor {
            fn visit_assign(
                &mut self,
                place: &mir::Place<'tcx>,
                rvalue: &mir::Rvalue<'tcx>,
                _location: mir::Location,
            ) {
                if let mir::Rvalue::CopyForDeref { .. } = rvalue {
                    self.deref_temps.insert(place.local);
                }
            }
        }
        let mut visitor = Visitor {
            deref_temps: DenseBitSet::new_empty(body.local_decls.len()),
        };
        use mir::visit::Visitor as _;
        visitor.visit_body(&body);
        for (local, local_decl) in body.local_decls.iter_enumerated_mut() {
            let local_info = if visitor.deref_temps.contains(local) {
                mir::LocalInfo::DerefTemp
            } else {
                mir::LocalInfo::Boring
            };
            local_decl.local_info = mir::ClearCrossCrate::Set(Box::new(local_info));
        }
        MoveData::gather_moves(&body, self.tcx, |_| true)
    }

    fn zst_locals(&self) -> DenseBitSet<Local> {
        let typing_env = self.analysis_key().typing_env(self.tcx);
        let mut zst_locals = DenseBitSet::new_empty(self.body.local_decls.len());
        for (local, local_decl) in self.body.local_decls.iter_enumerated() {
            if self
                .tcx
                .layout_of(typing_env.as_query_input(local_decl.ty))
                .map(|l| l.is_zst())
                .unwrap_or(false)
            {
                zst_locals.insert(local);
            }
        }
        zst_locals
    }

    fn reassign_local_mutabilities(&mut self, move_data: &MoveData<'tcx>) {
        for local_decl in &mut self.body.local_decls {
            local_decl.mutability = mir::Mutability::Not;
        }

        let zst_locals = self.zst_locals();
        let mut marked = Vec::new();
        let mut results = MaybeInitializedPlaces::new(self.tcx, &self.body, move_data)
            .iterate_to_fixpoint(self.tcx, &self.body, None)
            .into_results_cursor(&self.body);
        for (block, data) in mir::traversal::preorder(&self.body) {
            // The analysis of a block keeps the binding of a local it moved out of, so an
            // assignment after the move writes to a defined local, as one to an initialized
            // local does.
            let mut init_in_block = HashSet::new();
            for statement_index in 0..=data.statements.len() {
                let loc = mir::Location {
                    statement_index,
                    block,
                };
                results.seek_before_primary_effect(loc);
                let MaybeReachable::Reachable(init_places) = results.get() else {
                    continue;
                };
                let init_locals = locals_of(init_places.iter(), move_data);
                init_in_block.extend(init_locals.iter().copied());
                let reassigned = assigned_local(data, statement_index)
                    .filter(|local| init_in_block.contains(local));
                let mut_locals = self.mut_locals(data, statement_index);
                tracing::info!(
                    ?init_locals,
                    ?mut_locals,
                    ?zst_locals,
                    ?statement_index,
                    ?block,
                    stmt = ?data.statements.get(statement_index),
                );
                for mut_local in mut_locals.iter() {
                    if init_locals.contains(&mut_local)
                        || reassigned == Some(mut_local)
                        || zst_locals.contains(mut_local)
                    {
                        marked.push(mut_local);
                        tracing::info!(?mut_local, ?statement_index, ?block, "marking mut");
                    }
                }
            }
        }
        marked.extend(self.assigned_params().iter());
        for local in marked {
            self.body.local_decls[local].mutability = mir::Mutability::Mut;
        }
    }

    /// The parameters that the body assigns as a whole. A parameter is initialized on entry, so
    /// an assignment to it while it is uninitialized follows a move out of it, which the check
    /// for initialized locals above does not see. From there on the local no longer holds the
    /// argument, while a non-flow parameter is taken to hold it at every block (`bind_locals`
    /// in `analyze::basic_block`); a mutable one is not.
    fn assigned_params(&self) -> DenseBitSet<Local> {
        struct Visitor {
            arg_count: usize,
            params: DenseBitSet<Local>,
        }
        impl<'tcx> mir::visit::Visitor<'tcx> for Visitor {
            fn visit_local(
                &mut self,
                local: Local,
                ctxt: mir::visit::PlaceContext,
                _location: mir::Location,
            ) {
                let is_param = (1..=self.arg_count).contains(&local.index());
                if is_param && ctxt.is_place_assignment() {
                    self.params.insert(local);
                }
            }
        }
        let mut visitor = Visitor {
            arg_count: self.body.arg_count,
            params: DenseBitSet::new_empty(self.body.local_decls.len()),
        };
        use mir::visit::Visitor as _;
        visitor.visit_body(&self.body);
        visitor.params
    }

    /// Scans the body for loop-invariant marker calls and groups them by
    /// enclosing loop header. Multiple invariants for the same header are kept
    /// in source order; the caller is responsible for AND'ing them. Each carries
    /// the marker it was written with and the scope of the marker call.
    fn collect_loop_invariant_annotations(
        &self,
    ) -> HashMap<BasicBlock, Vec<WrittenPrecondition<'tcx>>> {
        let mut loop_invariants: HashMap<_, Vec<_>> = HashMap::new();
        for (bb, data) in self.body.basic_blocks.iter_enumerated() {
            let Some(term) = &data.terminator else {
                continue;
            };
            let mir::TerminatorKind::Call { func, args, .. } = &term.kind else {
                continue;
            };
            let Some((def_id, marker_args)) = func.const_fn_def() else {
                continue;
            };
            let Some(marker) = self.ctx.def_ids().invariant_marker_kind(def_id) else {
                continue;
            };

            let (formula_def_id, generic_args) = if marker == InvariantMarker::ForLoopHistory {
                let formula_def_id = self
                    .ctx
                    .def_ids()
                    .for_loop_history()
                    .expect("`for` loop history formula is not defined");
                (formula_def_id, marker_args)
            } else {
                let arg_ty = args[0].node.ty(&self.body.local_decls, self.tcx);
                let mir_ty::TyKind::FnDef(formula_def_id, generic_args) = arg_ty.kind() else {
                    panic!("invariant marker argument must be a formula function item");
                };
                (*formula_def_id, *generic_args)
            };
            let formula_def_id = formula_def_id
                .as_local()
                .expect("invariant formula function must be local");
            let header = match Self::loop_header_of(&self.body, bb) {
                Some(header) => header,
                // A `for` loop whose body never reaches the loop head again (it always panics or
                // returns) is no loop in the MIR: there is no head for the history to hold at.
                None if marker == InvariantMarker::ForLoopHistory => continue,
                None => panic!("no enclosing loop header for invariant marker at {bb:?}"),
            };
            loop_invariants
                .entry(header)
                .or_default()
                .push(WrittenPrecondition {
                    formula_def_id,
                    generic_args,
                    kind: WrittenPreconditionKind::LoopInvariant(marker),
                    scope: term.source_info.scope,
                    from_enclosing_loop: false,
                });
        }
        self.extend_histories_to_inner_loops(&mut loop_invariants);
        loop_invariants
    }

    /// Conjoins the history of each `for` loop at the heads of the loops nested in it too. A
    /// loop head's type holds only its invariant, so without it a written invariant of an inner
    /// loop, which cannot name the outer loop's ghosts, would leave them arbitrary when the inner
    /// loop exits. The inner loops do not change them, so the history holds at their heads as it
    /// does at the outer head. An inner head gets the histories in the order of the outer heads,
    /// so that the query does not depend on the order of the map.
    fn extend_histories_to_inner_loops(
        &self,
        loop_invariants: &mut HashMap<BasicBlock, Vec<WrittenPrecondition<'tcx>>>,
    ) {
        let mut histories: Vec<_> = loop_invariants
            .iter()
            .flat_map(|(&header, invariants)| {
                invariants
                    .iter()
                    .filter(|invariant| {
                        invariant.kind
                            == WrittenPreconditionKind::LoopInvariant(
                                InvariantMarker::ForLoopHistory,
                            )
                    })
                    .map(move |invariant| (header, *invariant))
            })
            .collect();
        histories.sort_by_key(|&(header, _)| header);
        for (outer, history) in histories {
            let blocks = self
                .natural_loop(outer)
                .expect("a `for` loop history is at a loop head");
            for inner in blocks {
                if inner == outer || Self::loop_header_of(&self.body, inner) != Some(inner) {
                    continue;
                }
                loop_invariants
                    .entry(inner)
                    .or_default()
                    .push(WrittenPrecondition {
                        from_enclosing_loop: true,
                        ..history
                    });
            }
        }
    }

    /// Walks up the dominator tree from the marker block to the innermost
    /// enclosing loop header: the first dominator that needs its own
    /// precondition (in-degree >= 2) and has a back edge.
    fn loop_header_of(body: &Body<'_>, marker_bb: BasicBlock) -> Option<BasicBlock> {
        let doms = body.basic_blocks.dominators();
        let preds = body.basic_blocks.predecessors();
        let mut cur = Some(marker_bb);
        while let Some(bb) = cur {
            if analyze::basic_block::needs_own_precondition(body, bb)
                && preds[bb].iter().any(|&p| doms.dominates(bb, p))
            {
                return Some(bb);
            }
            cur = doms.immediate_dominator(bb);
        }
        None
    }

    /// Whether every variable the formula of `invariant` names is a parameter of `bty`.
    fn binds_all_names_at(
        &self,
        invariant: &WrittenPrecondition<'tcx>,
        bty: &BasicBlockType,
    ) -> bool {
        let formula_fn = self
            .ctx
            .formula_fn_with_args(
                invariant.formula_def_id,
                invariant.generic_args,
                self.owner_fn_id,
            )
            .expect("invariant formula function is not registered");
        formula_fn.param_idents().iter().all(|ident| {
            let name = ident.expect("invariant parameters must be named");
            self.local_in_scope(name, invariant.scope)
                .is_some_and(|local| bty.param_of_local(local).is_some())
        })
    }

    /// The local the name `name` stands for in `scope`, as Rust's shadowing resolves it.
    fn local_in_scope(
        &self,
        name: rustc_span::symbol::Ident,
        scope: mir::SourceScope,
    ) -> Option<Local> {
        analyze::basic_block::bindings_in_scope(self.tcx, &self.body, name, scope)
            .into_iter()
            .find_map(|vdi| match &vdi.value {
                mir::VarDebugInfoContents::Place(place) if place.projection.is_empty() => {
                    Some(place.local)
                }
                _ => None,
            })
    }

    /// The argument local the identifier `name` names
    /// ([`analyze::basic_block::names_binding`]).
    fn function_param_local_of_name(&self, name: rustc_span::symbol::Ident) -> Option<Local> {
        analyze::basic_block::function_param_local_of_name(self.tcx, &self.body, name)
    }

    fn expand_model_projection(&self, ty: mir_ty::Ty<'tcx>) -> mir_ty::Ty<'tcx> {
        if let mir_ty::Alias(mir_ty::AliasTyKind::Projection, ty) = ty.kind() {
            if let Some(model_ty_def_id) = self.ctx.def_ids.model_ty() {
                let arg_ty = ty.args.type_at(0);

                if ty.def_id == model_ty_def_id {
                    return arg_ty;
                }
            }
        }
        ty
    }

    /// The source text of the type an invariant writes for its parameter `ident`, the `idx`-th:
    /// the self type of the formula function's `<T as Model>::Ty`. `None` for `&str`, whose
    /// parameter is `NoModel`, and where `T` ends or starts with tokens `thrust_macros` made
    /// (`Closure<F>` for a closure type parameter), whose span is the macro's.
    fn invariant_param_source_text(
        &self,
        formula_def_id: LocalDefId,
        idx: usize,
        ident: rustc_span::symbol::Ident,
    ) -> Option<String> {
        let decl = self.tcx.hir_node_by_def_id(formula_def_id).fn_decl()?;
        let rustc_hir::TyKind::Path(rustc_hir::QPath::Resolved(Some(qself), _)) =
            decl.inputs[idx].kind
        else {
            return None;
        };
        let span = qself.span;
        if span.ctxt() != ident.span.ctxt() || span.lo() <= ident.span.hi() {
            return None;
        }
        self.tcx.sess.source_map().span_to_snippet(span).ok()
    }

    /// Stops unless `written_ty`, the type an invariant (or another formula, `what`) gives its
    /// parameter `name`, is the type of `local`, the variable the parameter names, up to
    /// normalization and lifetimes.
    #[allow(clippy::too_many_arguments)]
    fn check_invariant_param_ty(
        &self,
        what: &str,
        span: rustc_span::Span,
        name: rustc_span::Symbol,
        written_ty: mir_ty::Ty<'tcx>,
        written_text: &str,
        local: Local,
        local_desc: String,
    ) {
        let local_ty = self.body.local_decls[local].ty;
        if spec_param_mismatch(self.ctx, self.local_def_id, written_ty, local_ty).is_some() {
            self.tcx.dcx().span_fatal(
                span,
                format!(
                    "{what} gives `{name}` the type `{written_text}`, \
                     but {local_desc} has type `{local_ty}`"
                ),
            );
        }
    }

    /// Translates the formula function of a written block precondition (`site`: a loop invariant) into a precondition refinement over `bty`'s parameters. Each
    /// formula parameter names a variable of the block and is mapped to the corresponding
    /// basic-block parameter.
    ///
    /// A loop invariant's parameter typed `FnParam<..>` instead names the enclosing function's
    /// parameter of that name, and stands for its value on entry rather than the
    /// loop-carried one. The receiver participates under the name `self`, the name
    /// its debug info carries; the lifted formula function spells it
    /// `__thrust_self`, which [`analyze::annot_fn::lifted_param_source_name`] maps
    /// back before the lookup. A parameter written `old!(x)` (lifted as `__thrust_old_x`,
    /// [`analyze::annot_fn::entry_value_param_name`]) stands for the entry value of the
    /// parameter `x` as well, with `x`'s own type, so that the formula can also name `x`'s
    /// loop-carried value.
    ///
    /// The history of a `for` loop (`InvariantMarker::ForLoopHistory`) names the loop's ghosts,
    /// which have the same names in every loop; they are resolved in the scope of the marker
    /// call, where those of the innermost loop shadow the others.
    fn build_written_precondition(
        &self,
        site: &WrittenPrecondition<'tcx>,
        bty: &BasicBlockType,
    ) -> rty::Refinement<rty::FunctionParamIdx> {
        let WrittenPrecondition {
            formula_def_id,
            generic_args,
            ..
        } = *site;
        let formula_fn = self
            .ctx
            .formula_fn_with_args(formula_def_id, generic_args, self.owner_fn_id)
            .expect("written precondition formula function is not registered");
        let idents = formula_fn.param_idents();
        let sig = self
            .tcx
            .fn_sig(formula_def_id.to_def_id())
            .instantiate(self.tcx, generic_args);
        let written_sig = self.tcx.instantiate_bound_regions_with_erased(sig);

        let mapping: Vec<rty::FunctionParamIdx> = idents
            .iter()
            .zip(sig.skip_binder().inputs())
            .zip(written_sig.inputs())
            .enumerate()
            .map(|(idx, ((ident, input_ty), written_input_ty))| {
                let ident = ident.expect("written precondition parameters must be named");
                let written_ty = spec_param_written_ty(self.ctx, *written_input_ty);
                let written_text = self
                    .invariant_param_source_text(formula_def_id, idx, ident)
                    .unwrap_or_else(|| {
                        spec_param_compared_ty(self.ctx, self.local_def_id, written_ty).to_string()
                    });
                let input_ty = self.lifted_param_ty(*input_ty);
                tracing::debug!(?ident, ?input_ty, "resolving");
                self.written_precondition_param(
                    site,
                    bty,
                    ident,
                    input_ty,
                    written_ty,
                    &written_text,
                )
            })
            .collect();

        formula_fn
            .formula()
            .clone()
            .subst_var(|idx| chc::Term::var(rty::RefinedTypeVar::Free(mapping[idx.index()])))
            .into()
    }

    /// The parameter of `bty` that the formula parameter `ident` of a written precondition
    /// stands for.
    fn written_precondition_param(
        &self,
        site: &WrittenPrecondition<'tcx>,
        bty: &BasicBlockType,
        ident: rustc_span::symbol::Ident,
        input_ty: mir_ty::Ty<'tcx>,
        written_ty: mir_ty::Ty<'tcx>,
        written_text: &str,
    ) -> rty::FunctionParamIdx {
        let name = analyze::annot_fn::lifted_param_source_name(ident);
        if let Some(param_name) = analyze::annot_fn::entry_value_param_name(ident) {
            tracing::debug!("entry value: {param_name}");
            let local = self
                .function_param_local_of_name(param_name)
                .unwrap_or_else(|| {
                    self.tcx.dcx().span_fatal(
                        ident.span,
                        format!(
                            "loop invariant refers to `old!({param_name})`, but `{param_name}` \
                             is not a parameter of the function"
                        ),
                    )
                });
            self.check_invariant_param_ty(
                site.kind.what(),
                ident.span,
                rustc_span::Symbol::intern(&format!("old!({param_name})")),
                written_ty,
                written_text,
                local,
                format!("the function parameter `{param_name}`"),
            );
            let param_idx = crate::analyze::function_param_of_local(local);
            return bty.param_of_outer_fn_param(param_idx).unwrap();
        }
        if self.is_fn_param_wrapper(input_ty) {
            tracing::debug!("fn_param_local: {input_ty:?}");
            let local = self.function_param_local_of_name(name).unwrap_or_else(|| {
                    self.tcx.dcx().fatal(format!(
                        "loop invariant refers to `{name}` via FnParam, but it is not a function parameter"
                    ))
                });
            let mir_ty::TyKind::Adt(_, fn_param_args) = written_ty.kind() else {
                panic!("`FnParam` parameter written as {written_ty:?}");
            };
            self.check_invariant_param_ty(
                site.kind.what(),
                ident.span,
                name.name,
                fn_param_args.type_at(0),
                written_text,
                local,
                format!("the function parameter `{name}`"),
            );
            let param_idx = crate::analyze::function_param_of_local(local);
            return bty.param_of_outer_fn_param(param_idx).unwrap();
        }
        tracing::debug!("local: {input_ty:?}");
        // The binding in scope at the marker, as the liveness of the names the formula reads
        // takes it: a shadowed outer binding is not the one read.
        let local = self
            .local_in_scope(name, site.scope)
            .filter(|&local| bty.param_of_local(local).is_some())
            .unwrap_or_else(|| site.kind.fatal_unresolved_name(self.tcx, name.name));
        self.check_invariant_param_ty(
            site.kind.what(),
            ident.span,
            name.name,
            written_ty,
            written_text,
            local,
            format!("`{name}` {}", site.kind.position()),
        );
        bty.param_of_local(local).unwrap()
    }

    /// The body with each call that reads locals the MIR does not name at it
    /// ([`Self::ghost_reads`]) also using them, as operands, and each block that builds a value whose
    /// length is a ghost argument mentioning it, so that its liveness is the runtime
    /// liveness extended to the ghost reads; `None` when the body has neither. A loop
    /// invariant's marker sits at the start of the loop body, so a local only the invariant reads
    /// is live at the loop header, as a ghost local Creusot's invariants read is.
    fn body_with_ghost_reads(&self) -> Option<Body<'tcx>> {
        let reads: Vec<_> = self
            .body
            .basic_blocks
            .iter_enumerated()
            .map(|(bb, data)| (bb, self.ghost_reads(data.terminator())))
            .filter(|(_, places)| !places.is_empty())
            .collect();
        let lengths: Vec<_> = self
            .body
            .basic_blocks
            .iter_enumerated()
            .map(|(bb, data)| (bb, self.ghost_lengths_of_built(data)))
            .filter(|(_, locals)| !locals.is_empty())
            .collect();
        if reads.is_empty() && lengths.is_empty() {
            return None;
        }
        let mut body = self.body.clone();
        for (bb, locals) in lengths {
            let block = &mut body.basic_blocks.as_mut()[bb];
            let source_info = block.terminator().source_info;
            let reads = locals.into_iter().map(|local| {
                let place = Box::new(mir::Place::from(local));
                mir::Statement::new(source_info, mir::StatementKind::PlaceMention(place))
            });
            block.statements.splice(0..0, reads);
        }
        for (bb, places) in reads {
            let terminator = body.basic_blocks.as_mut()[bb].terminator_mut();
            let span = terminator.source_info.span;
            let mir::TerminatorKind::Call { args, .. } = &mut terminator.kind else {
                unreachable!("only a call has ghost reads");
            };
            let reads = places.into_iter().map(|place| {
                let node = mir::Operand::Copy(place);
                rustc_span::source_map::Spanned { node, span }
            });
            *args = args.iter().cloned().chain(reads).collect();
        }
        Some(body)
    }

    /// The ghost arguments of this body ([`analyze::ghost_const`]) that are lengths to prove of the
    /// structs and enums built in the block `data`.
    fn ghost_lengths_of_built(&self, data: &mir::BasicBlockData<'tcx>) -> Vec<Local> {
        let built = data.statements.iter().filter_map(|stmt| match &stmt.kind {
            mir::StatementKind::Assign(assign) => match &assign.1 {
                mir::Rvalue::Aggregate(kind, _) => match **kind {
                    mir::AggregateKind::Adt(did, _, args, _, _) => {
                        Some(mir_ty::Ty::new_adt(self.tcx, self.tcx.adt_def(did), args))
                    }
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        });
        let tys = built
            .filter(|ty| self.type_builder.is_unknown_length_to_prove(*ty))
            .collect();
        analyze::ghost_const::ghost_locals_named(self.ctx, self.analysis_key(), tys)
    }

    /// The places a call reads that its operands do not name: the variables of a formula
    /// (`ghost!`, `proof_assert!`, `assume!`, and a written loop invariant), and the ghost
    /// arguments of this body ([`analyze::ghost_const`]) that a call passes on as const arguments,
    /// or that the types of a `ghost!` or `choose!` name, as the lengths of its arrays.
    fn ghost_reads(&self, terminator: &mir::Terminator<'tcx>) -> Vec<mir::Place<'tcx>> {
        let mir::TerminatorKind::Call {
            func,
            args,
            destination,
            ..
        } = &terminator.kind
        else {
            return Vec::new();
        };
        let mir::SourceInfo { span, scope } = terminator.source_info;
        let Some(names) = self.ghost_term_reads(func, args, scope, span) else {
            return self.ghost_consts_passed_by(func);
        };
        let mut places: Vec<_> = names
            .into_iter()
            .flat_map(|name| {
                analyze::basic_block::bindings_in_scope(self.tcx, &self.body, name, scope)
            })
            .filter_map(|vdi| match &vdi.value {
                mir::VarDebugInfoContents::Place(place) => Some(*place),
                _ => None,
            })
            .map(|place| {
                self.window_reads
                    .read_by_formula(self.tcx, &self.body, span, place)
            })
            .collect();
        let marker =
            analyze::basic_block::formula_marker_call(self.ctx, &self.body.local_decls, func, args);
        if marker.is_some_and(|(marker, _, _)| marker.makes_ghost_value()) {
            let made = destination.ty(&self.body.local_decls, self.tcx).ty;
            let read = places
                .iter()
                .map(|place| place.ty(&self.body.local_decls, self.tcx).ty);
            let tys = std::iter::once(made).chain(read).collect();
            let key = self.analysis_key();
            let lengths = analyze::ghost_const::ghost_locals_named(self.ctx, key, tys);
            places.extend(lengths.into_iter().map(mir::Place::from));
        }
        places
    }

    /// The locals of the ghost const arguments of this body that a call of `func`, or the lemma
    /// call a `use_lemma!(forall(..))` marker `func` quantifies, passes on, or that its check reads.
    fn ghost_consts_passed_by(&self, func: &mir::Operand<'tcx>) -> Vec<mir::Place<'tcx>> {
        let forall_marker = self.ctx.def_ids().lemma_forall_marker();
        let callee = match analyze::lemma::quantified_use_closure(func, forall_marker) {
            Some((closure, closure_args)) => {
                let typing_env = self.analysis_key().typing_env(self.tcx);
                analyze::lemma::quantified_use(self.tcx, typing_env, closure, closure_args)
                    .ok()
                    .map(|quantified| (quantified.lemma, quantified.generic_args))
            }
            None => func.const_fn_def(),
        };
        let Some((callee, args)) = callee else {
            return Vec::new();
        };
        let key = self.analysis_key();
        let mut locals = analyze::ghost_const::ghost_locals_passed(self.ctx, key, callee, args);
        // The lengths that an argument at a type parameter is required to have.
        use mir_ty::TypeVisitableExt as _;
        let sig = self.tcx.fn_sig(callee).skip_binder().skip_binder();
        if sig.inputs().iter().any(|ty| ty.has_non_region_param()) {
            let tys = args.types().collect();
            locals.extend(analyze::ghost_const::ghost_locals_named(self.ctx, key, tys));
        }
        locals.into_iter().map(mir::Place::from).collect()
    }

    /// The formula function of a call whose formula reads live variables by name, with its
    /// generic arguments and the first parameter that names one: a formula marker (`ghost!`,
    /// `proof_assert!`, `assume!`, and the ghost markers of a `for` loop's `iter_old` and
    /// `produced`) or a written loop invariant (`invariant!`, `partial_invariant!`); `None` for
    /// any other call, the history marker of a `for` loop included, whose ghosts its desugaring
    /// keeps live.
    fn formula_read_call(
        &self,
        func: &mir::Operand<'tcx>,
        args: &[rustc_span::source_map::Spanned<mir::Operand<'tcx>>],
    ) -> Option<(LocalDefId, mir_ty::GenericArgsRef<'tcx>, usize)> {
        if let Some((marker, formula_def_id, generic_args)) =
            analyze::basic_block::formula_marker_call(self.ctx, &self.body.local_decls, func, args)
        {
            return Some((formula_def_id, generic_args, marker.first_named_param()));
        }
        let (def_id, _) = func.const_fn_def()?;
        let marker = self.ctx.def_ids().invariant_marker_kind(def_id)?;
        if marker == InvariantMarker::ForLoopHistory {
            return None;
        }
        let arg_ty = args[0].node.ty(&self.body.local_decls, self.tcx);
        let mir_ty::TyKind::FnDef(formula_def_id, generic_args) = arg_ty.kind() else {
            panic!("invariant marker argument must be a formula function item");
        };
        let formula_def_id = formula_def_id
            .as_local()
            .expect("invariant formula function must be local");
        Some((formula_def_id, generic_args, 0))
    }

    /// The type `ty` of a formula's parameter as the invariant reads it: the lifted projection
    /// `<T as Model>::Ty`, normalized and expanded (so `FnParam<_>` shows as itself). `ty` is at
    /// the generic arguments the body names the formula function with, so it is normalized where
    /// the body is analyzed: the formula function numbers its parameters itself.
    fn lifted_param_ty(&self, ty: mir_ty::Ty<'tcx>) -> mir_ty::Ty<'tcx> {
        let ty = self
            .tcx
            .try_normalize_erasing_regions(self.analysis_key().typing_env(self.tcx), ty)
            .unwrap_or(ty);
        self.expand_model_projection(ty)
    }

    /// Whether a formula parameter's type, as `lifted_param_ty` gives it, is `FnParam<_>`.
    fn is_fn_param_wrapper(&self, ty: mir_ty::Ty<'tcx>) -> bool {
        ty.ty_adt_def()
            .is_some_and(|def| Some(def.did()) == self.ctx.def_ids().fn_param_wrapper())
    }

    /// The names of the variables the formula of a call of `formula_read_call` reads, leaving
    /// out the function parameters a loop invariant names through `FnParam` or `old!`, which are
    /// read at the function's entry; `None` for any other call.
    fn ghost_term_reads(
        &self,
        func: &mir::Operand<'tcx>,
        args: &[rustc_span::source_map::Spanned<mir::Operand<'tcx>>],
        scope: mir::SourceScope,
        span: rustc_span::Span,
    ) -> Option<Vec<rustc_span::symbol::Ident>> {
        let (formula_def_id, generic_args, first_named_param) =
            self.formula_read_call(func, args)?;
        let generic_args = analyze::basic_block::resolve_closure_local_args(
            self.ctx,
            &self.body,
            scope,
            span,
            formula_def_id,
            generic_args,
        );
        // Read from the signature, not from a translation of the formula: a closure of a generic
        // body that the formula names has no function type before the body is analyzed. A
        // formula without `|f: _|` is translated here as before, which fixes the order in which
        // its predicates are numbered.
        if !self
            .tcx
            .generics_of(formula_def_id.to_def_id())
            .own_params
            .iter()
            .any(analyze::basic_block::is_closure_local_param)
        {
            self.ctx
                .formula_fn_with_args(formula_def_id, generic_args, self.owner_fn_id)
                .expect("marker formula function is not registered");
        }
        let inputs = self
            .tcx
            .fn_sig(formula_def_id.to_def_id())
            .instantiate(self.tcx, generic_args)
            .skip_binder()
            .inputs();
        let names = self
            .tcx
            .fn_arg_idents(formula_def_id.to_def_id())
            .iter()
            .zip(inputs)
            .skip(first_named_param)
            .filter(|(_, ty)| !self.is_fn_param_wrapper(self.lifted_param_ty(**ty)))
            .map(|(ident, _)| ident.expect("formula parameters must be named"))
            .filter(|ident| analyze::annot_fn::entry_value_param_name(*ident).is_none())
            .map(analyze::annot_fn::lifted_param_source_name)
            .collect();
        Some(names)
    }

    fn refine_basic_blocks(&mut self, move_data: &MoveData<'tcx>) {
        let loop_invariants = self.collect_loop_invariant_annotations();
        for (header, invariants) in &loop_invariants {
            let formulas = invariants
                .iter()
                .filter(|invariant| {
                    invariant.kind
                        != WrittenPreconditionKind::LoopInvariant(InvariantMarker::ForLoopHistory)
                })
                .map(|invariant| invariant.formula_def_id);
            self.ctx
                .record_invariant_annotations(self.local_def_id, *header, formulas);
        }
        let zst_locals = self.zst_locals();
        let mut results = MaybeLiveLocals
            .iterate_to_fixpoint(self.tcx, &self.body, None)
            .into_results_cursor(&self.body);
        // Ghost terms read locals the MIR does not use, so a local a ghost term reads is a
        // parameter of every block up to the read, while its drops, and so the resolution of a
        // `&mut`, stay where the runtime liveness puts them.
        let ghost_read_body = self.body_with_ghost_reads();
        let mut ghost_live = ghost_read_body.as_ref().map(|body| {
            MaybeLiveLocals
                .iterate_to_fixpoint(self.tcx, body, None)
                .into_results_cursor(body)
        });
        let mut ever_init = EverInitializedPlaces::new(&self.body, move_data)
            .iterate_to_fixpoint(self.tcx, &self.body, None)
            .into_results_cursor(&self.body);
        let mut uninit = MaybeUninitializedPlaces::new(self.tcx, &self.body, move_data)
            .iterate_to_fixpoint(self.tcx, &self.body, None)
            .into_results_cursor(&self.body);
        let resolved_at_drops = self
            .ctx
            .params_resolved_at_drops(&self.type_builder, &self.body.local_decls);
        let holds_param_resolved_at_drops = |ty: mir_ty::Ty<'tcx>| {
            ty.walk().any(|arg| {
                matches!(arg.as_type().map(|ty| *ty.kind()),
                    Some(mir_ty::TyKind::Param(param)) if resolved_at_drops.contains(&param))
            })
        };
        let mut moves = analyze::basic_block::MoveState {
            tcx: self.tcx,
            typing_env: self.analysis_key().typing_env(self.tcx),
            move_data,
            uninit: &mut uninit,
            holds_param_resolved_at_drops: &holds_param_resolved_at_drops,
        };

        let mut builder = analyze::basic_block::DropPoints::builder(&self.body);
        for (bb, _data) in mir::traversal::postorder(&self.body) {
            let span = tracing::info_span!("refine_basic_block", ?bb, bb_index = bb.as_u32());
            let _guard = span.enter();

            self.drop_points
                .insert(bb, builder.build(&mut results, &mut moves, bb));
            results.seek_to_block_start(bb);
            // A local never set on any path here is live only for a drop that its drop flag
            // skips, and holds no value, so it is no parameter of the block; an edge into a block
            // where it may be set passes it as any value. A ZST's one value needs no setting.
            ever_init.seek_to_block_start(bb);
            let ever_set = locals_of(
                ever_init
                    .get()
                    .iter()
                    .map(|init| move_data.inits[init].path),
                move_data,
            );
            let carried = match &mut ghost_live {
                Some(ghost_live) => {
                    ghost_live.seek_to_block_start(bb);
                    ghost_live.get().clone()
                }
                None => results.get().clone(),
            };
            let mut live_locals: Vec<_> = carried
                .iter()
                .filter(|local| zst_locals.contains(*local) || ever_set.contains(local))
                .map(|in_local| {
                    let decl = &self.body.local_decls[in_local];
                    let type_and_mut = TypeAndMut {
                        ty: decl.ty,
                        mutbl: decl.mutability,
                    };
                    (in_local, type_and_mut)
                })
                .collect();
            // TODO: ad-hoc
            if bb == mir::START_BLOCK {
                for a in self.body.args_iter() {
                    if results.get().contains(a) {
                        continue;
                    }
                    if !live_locals.iter().any(|(l, _)| *l == a) {
                        let decl = &self.body.local_decls[a];
                        let type_and_mut = TypeAndMut {
                            ty: decl.ty,
                            mutbl: decl.mutability,
                        };
                        live_locals.push((a, type_and_mut));
                    }
                    self.drop_points
                        .get_mut(&bb)
                        .unwrap()
                        .before_statements
                        .push(a);
                }
            }
            let previous = self
                .ctx
                .enter_template_site(analyze::TemplateSite::Block(self.local_def_id, bb));
            // function return type is basic block return type
            let ret_ty = self.body.local_decls[mir::RETURN_PLACE].ty;
            if let Some(invariants) = loop_invariants.get(&bb) {
                // A user-supplied loop invariant fully replaces inference: build
                // the block type without a precondition pvar and install the
                // invariant as its precondition. Multiple `invariant!` calls at
                // the same header are AND'd in source order.
                //
                // When one of them is partial (`partial_invariant!`), the block
                // instead keeps the template's predicate variable and the
                // invariants are conjoined to it, so inference fills in what the
                // annotations leave out.
                let mut own = invariants
                    .iter()
                    .filter(|invariant| !invariant.from_enclosing_loop)
                    .peekable();
                let partial = own.peek().is_none()
                    || own.any(|invariant| {
                        invariant.kind
                            != WrittenPreconditionKind::LoopInvariant(InvariantMarker::Full)
                    });
                let mut bty = if partial {
                    self.type_builder
                        .for_template(&mut self.ctx)
                        .build_basic_block(&self.body, live_locals, ret_ty)
                } else {
                    self.type_builder
                        .build_basic_block(&self.body, live_locals, ret_ty)
                };
                let mut inv = rty::Refinement::top();
                for invariant in invariants {
                    if invariant.from_enclosing_loop && !self.binds_all_names_at(invariant, &bty) {
                        continue;
                    }
                    let one = self.build_written_precondition(invariant, &bty);
                    inv.push_conj(one);
                }
                // For a full invariant the block's precondition holds only what the types of its
                // parameters say (see `FunctionTemplateTypeBuilder::build`), so conjoining
                // keeps that and adds the invariant.
                bty.conjoin_precondition(inv);
                self.ctx
                    .register_basic_block_ty_with_precondition(self.analysis_key(), bb, bty);
            } else if analyze::basic_block::needs_own_precondition(&self.body, bb) {
                let bty = self
                    .type_builder
                    .for_template(&mut self.ctx)
                    .build_basic_block(&self.body, live_locals, ret_ty);
                self.ctx
                    .register_basic_block_ty_with_precondition(self.analysis_key(), bb, bty);
            } else {
                // The block inherits its predecessor's outgoing env state as its
                // precondition, materialized lazily during the predecessor's
                // analysis. Record only unrefined type here.
                let bty = self
                    .type_builder
                    .build_basic_block(&self.body, live_locals, ret_ty);
                self.ctx
                    .register_basic_block_ty_without_precondition(self.analysis_key(), bb, bty);
            };
            self.ctx.leave_template_site(previous);
        }
    }

    fn analyze_basic_blocks(&mut self, expected_fn_ty: &rty::RefinedType) {
        let expected_fn_ty = expected_fn_ty.ty.as_function().unwrap();
        let mut entry = self
            .ctx
            .basic_block_ty(self.analysis_key(), mir::START_BLOCK)
            .clone();
        let mut expected_entry = expected_fn_ty.clone();
        self.elaborate_mut_params(&mut expected_entry);
        for idx in entry.as_ref().params.indices().collect::<Vec<_>>() {
            let argument = match entry.param_kind(idx) {
                crate::refine::BasicBlockTypeParamKind::Local(local, _) => self
                    .body
                    .args_iter()
                    .position(|arg| arg == local)
                    .map(rty::FunctionParamIdx::from),
                crate::refine::BasicBlockTypeParamKind::OuterFnParam(argument) => Some(argument),
                crate::refine::BasicBlockTypeParamKind::Synthetic => None,
                crate::refine::BasicBlockTypeParamKind::Captured => unreachable!(),
            };
            if let Some(argument) = argument {
                let ty = expected_entry.params[argument].ty.clone().map_var(|arg| {
                    entry
                        .param_of_local(analyze::local_of_function_param(arg))
                        .unwrap()
                });
                entry.set_param_type(idx, ty);
            }
        }
        self.ctx.register_basic_block_ty_with_precondition(
            self.analysis_key(),
            mir::START_BLOCK,
            entry,
        );
        let values = self
            .ctx
            .values_of_run(&self.type_builder, &self.body.local_decls);
        let values = Rc::new(values);
        // Reverse postorder guarantees each block that inherits its precondition
        // is visited after the predecessor that lazily materialized its type.
        for (bb, data) in mir::traversal::reverse_postorder(&self.body) {
            if data.is_cleanup {
                continue;
            }
            let rty = self
                .ctx
                .basic_block_ty_with_precondition(self.analysis_key(), bb)
                .clone();
            let drop_points = self.drop_points[&bb].clone();
            self.ctx
                .basic_block_analyzer(self.analysis_key(), bb)
                .body(self.body.clone())
                .drop_points(drop_points)
                .window_reads(self.window_reads.clone())
                .values_of_run(Rc::clone(&values))
                .run(&rty, expected_fn_ty);
        }
    }

    fn elaborate_mut_params(&self, fn_ty: &mut rty::FunctionType) {
        if self.body.arg_count == 0 {
            return;
        }

        for (param_idx, param_ty) in fn_ty.params.iter_enumerated_mut() {
            let ty = if self.is_mut_param(param_idx) {
                rty::PointerType::own(param_ty.ty.clone()).into()
            } else {
                param_ty.ty.clone()
            };
            *param_ty = rty::RefinedType::new(
                ty,
                param_ty
                    .refinement
                    .clone()
                    .subst_value_var(|| {
                        if self.is_mut_param(param_idx) {
                            chc::Term::var(rty::RefinedTypeVar::Value).box_current()
                        } else {
                            chc::Term::var(rty::RefinedTypeVar::Value)
                        }
                    })
                    .subst_free_var(|v| {
                        if self.is_mut_param(v) {
                            chc::Term::var(v).box_current()
                        } else {
                            chc::Term::var(v)
                        }
                    }),
            );
        }

        fn_ty.ret.refinement = fn_ty.ret.refinement.clone().subst_free_var(|v| {
            if self.is_mut_param(v) {
                chc::Term::var(v).box_current()
            } else {
                chc::Term::var(v)
            }
        });
    }

    /// Drop excessive parameters from the BB-side entry function type that do not
    /// correspond to any function argument. These are introduced by ZST locals whose
    /// liveness analysis treats them as live without an explicit def.
    fn drop_bb_zst_params(&self, bb_ty: &BasicBlockType) -> rty::FunctionType {
        let mut fn_ty = bb_ty.to_function_ty();
        let arg_locals: HashSet<_> = self.body.args_iter().collect();

        for idx in bb_ty.local_params().rev() {
            let local = bb_ty.local_of_param(idx).unwrap();
            if !arg_locals.contains(&local) {
                fn_ty.remove_param(idx);
            }
        }

        // A function type must keep at least one parameter to host the precondition
        // predicate. When the function has no real argument, both the expected type and
        // the BB type carry a synthetic unit parameter (see
        // `crate::refine::TypeBuilder::build_basic_block`). That synthetic has no
        // backing local, so it survives the drop loop untouched. If instead the entry
        // block exposed only ZST-local parameters (e.g. `RETURN_PLACE`), dropping them
        // empties the type, and we re-introduce the synthetic unit parameter carrying
        // the precondition refinement of the last dropped parameter.
        if self.body.arg_count == 0 && fn_ty.params.is_empty() {
            let refinement = bb_ty.as_ref().last_param().unwrap().refinement.clone();
            fn_ty
                .params
                .push(rty::RefinedType::new(rty::Type::unit(), refinement));
        }

        fn_ty
    }

    /// Drop function parameters from `expected_ty` whose corresponding local is unused
    /// (and thus not represented) in the BB-side entry function type.
    fn drop_unused_expected_params(
        &self,
        expected_ty: &mut rty::FunctionType,
        bb_ty: &BasicBlockType,
    ) {
        if self.body.arg_count == 0 {
            return;
        }
        let arg_locals: HashSet<_> = self.body.args_iter().collect();
        let present_arg_locals: HashSet<_> = bb_ty
            .locals()
            .filter(|local| arg_locals.contains(local))
            .collect();
        for idx in expected_ty.params.indices().rev() {
            let arg_local = analyze::local_of_function_param(idx);
            if !present_arg_locals.contains(&arg_local) {
                expected_ty.remove_param(idx);
            }
        }
    }

    /// Adds to `fn_ty`, whose last parameters are the ghost const arguments, that an array
    /// parameter `[T; N]`, or one behind a reference or in a box, is as long as the argument for
    /// `N`. The type of the parameter gives this, as it gives the length where that is a value
    /// ([`rty::Type::Seq`]'s `fixed_len`), so the body assumes it and no caller has to show it.
    fn assume_ghost_array_lengths(&self, fn_ty: &mut rty::FunctionType) {
        let ghosts = analyze::ghost_const::ghost_consts(self.ctx, self.local_def_id.to_def_id());
        if ghosts.is_empty() {
            return;
        }
        // The declared types name `N` also where the body is analyzed at an instance.
        let sig = self.tcx.fn_sig(self.local_def_id).instantiate_identity();
        let sig = self.tcx.instantiate_bound_regions_with_erased(sig);
        let typing_env = mir_ty::TypingEnv::post_analysis(self.tcx, self.local_def_id);
        let param_tys = analyze::normalize(self.tcx, typing_env, sig.inputs().to_vec());
        let first = param_tys.len();
        for (idx, ty) in param_tys.into_iter().enumerate() {
            let param = rty::FunctionParamIdx::from_usize(idx);
            let value = chc::Term::var(rty::RefinedTypeVar::Free(param));
            let mut arrays = Vec::new();
            arrays_in(ty, value, &mut arrays);
            for (len, array) in arrays {
                let Some(position) = analyze::ghost_const::position_of(&ghosts, len) else {
                    continue;
                };
                let ghost = rty::FunctionParamIdx::from_usize(first + position);
                let ghost_value = chc::Term::var(rty::RefinedTypeVar::Value);
                fn_ty.params[ghost].extend_refinement(array.seq_len().equal_to(ghost_value).into());
            }
        }
    }

    fn assert_entry(&mut self, expected: &rty::RefinedType) {
        let mut entry_ty = self
            .ctx
            .basic_block_ty_with_precondition(self.analysis_key(), mir::START_BLOCK)
            .clone();
        tracing::debug!(expected = %expected.display(), entry = %entry_ty.display(), "assert_entry before");
        let mut expected = expected.ty.as_function().cloned().unwrap();
        self.assume_ghost_array_lengths(&mut expected);
        self.elaborate_mut_params(&mut expected);

        entry_ty.truncate_outer_fn_params();
        self.drop_unused_expected_params(&mut expected, &entry_ty);
        let entry_ty = self.drop_bb_zst_params(&entry_ty);

        tracing::debug!(expected = %expected.display(), entry = %entry_ty.display(), "assert_entry after");
        let clauses = rty::relate_sub_param_types(
            &entry_ty.params,
            &expected.params,
            Some(&self.ctx.enum_defs),
        );
        self.ctx.extend_clauses(clauses);
    }
}

impl<'tcx, 'ctx> Analyzer<'tcx, 'ctx> {
    pub fn new(ctx: &'ctx mut analyze::Analyzer<'tcx>, local_def_id: LocalDefId) -> Self {
        let tcx = ctx.tcx;
        let mut body = if tcx.is_mir_available(local_def_id) {
            tcx.optimized_mir(local_def_id).clone()
        } else {
            signature_body(tcx, local_def_id)
        };
        erase_for_loop_ghosts_without_iterator_spec(ctx, &mut body, local_def_id);
        let ghosts = analyze::ghost_const::ghost_consts(ctx, local_def_id.to_def_id());
        if !ghosts.is_empty() {
            analyze::ghost_const::add_ghost_args(tcx, &mut body, &ghosts);
        }
        let drop_points = Default::default();
        let (owner_fn_id, owner_fn_id_args) =
            if is_annotated_as_extern_spec_fn_impl(&tcx, &local_def_id) {
                let (def_id, args) = extern_spec_fn_target_def_id_impl(&tcx, &local_def_id, &body);
                (def_id, Some(args))
            } else {
                (local_def_id.to_def_id(), None)
            };
        let type_builder = ctx.type_builder(ctx.def_ids(), owner_fn_id);
        let generic_args = mir_ty::GenericArgs::identity_for_item(tcx, local_def_id);
        Self {
            ctx,
            tcx,
            local_def_id,
            owner_fn_id,
            owner_fn_id_args,
            body,
            generic_args,
            drop_points,
            window_reads: Default::default(),
            type_builder,
        }
    }

    pub fn local_def_id(&self) -> LocalDefId {
        self.local_def_id
    }

    pub fn analysis_key(&self) -> analyze::AnalysisKey<'tcx> {
        analyze::AnalysisKey::new(self.local_def_id, self.generic_args, self.owner_fn_id)
    }

    pub fn owner_fn_id(&mut self, owner_fn_id: DefId) -> &mut Self {
        tracing::debug!(
            "change owner_fn_id from {:?} to {:?}.",
            self.owner_fn_id,
            owner_fn_id
        );
        self.owner_fn_id = owner_fn_id;
        self.type_builder = self.ctx.type_builder(self.ctx.def_ids(), owner_fn_id);
        self
    }

    /// Reads an extern spec at the parameters of the function it specifies: each of its own
    /// parameters becomes the target's parameter its tail call passes it as
    /// ([`analyze::extern_spec::bind_spec_args`] at the target's identity arguments), so that its
    /// contract is stated over the target's generics, against which its owner `owner_fn_id` reads
    /// a parameter's index, rather than by position (a lifetime of the target's impl is no
    /// generic of a free-function spec when only its parameter types name it). A def that is no
    /// extern spec is left at its own arguments. A spec whose tail call does not bind the
    /// target's parameters (a fixed or repeated argument) is never read here: it is a narrower
    /// spec (`is_narrower_local_spec`), and reaching here with one is fatal.
    pub fn read_at_target_params(&mut self) -> &mut Self {
        let Some(target_args) = self.owner_fn_id_args else {
            return self;
        };
        let identity = mir_ty::GenericArgs::identity_for_item(self.tcx, self.owner_fn_id);
        let Some(args) = analyze::extern_spec::bind_spec_args_of_target(
            self.tcx,
            self.local_def_id,
            target_args,
            identity,
            self.targets_ghost_consts(),
        ) else {
            // `is_narrower_local_spec` sends a spec that does not bind here to the deferred path.
            self.tcx.dcx().span_fatal(
                self.tcx.def_span(self.local_def_id),
                "the extern spec's tail call does not bind the target's parameters",
            )
        };
        self.generic_args(args)
    }

    pub fn generic_args(&mut self, generic_args: mir_ty::GenericArgsRef<'tcx>) -> &mut Self {
        use mir_ty::TypeVisitableExt as _;

        self.generic_args = generic_args;
        let generic_args =
            analyze::body_args(self.tcx, self.local_def_id.to_def_id(), generic_args);
        let body = mir_ty::EarlyBinder::bind(self.body.clone()).instantiate(self.tcx, generic_args);
        // Substitution on its own leaves `<I as Iterator>::Item` behind as
        // `<Range as Iterator>::Item`. Resolving that projection has to happen here, while
        // the arguments still carry the real closure type: once the type builder has
        // swapped a closure for its model the impl no longer applies, the projection can
        // never be resolved, and it degrades into a fresh abstract sort that the rest of
        // the signature disagrees with. What reads the types of the body (the `&mut`s to
        // reborrow, the moves, the destructors) would also see nothing in the projection where
        // the type builder sees the type it stands for.
        let typing_env = if generic_args.has_param() {
            self.analysis_key().typing_env(self.tcx)
        } else {
            mir_ty::TypingEnv::fully_monomorphized()
        };
        self.body = analyze::normalize(self.tcx, typing_env, body);
        self
    }

    /// The blocks of the natural loops whose head is `bb`, or `None` if `bb` heads no loop.
    fn natural_loop(&self, bb: BasicBlock) -> Option<HashSet<BasicBlock>> {
        let dominators = self.body.basic_blocks.dominators();
        let preds = &self.body.basic_blocks.predecessors();
        let mut pending: Vec<_> = preds[bb]
            .iter()
            .copied()
            .filter(|&p| dominators.dominates(bb, p))
            .collect();
        if pending.is_empty() {
            return None;
        }
        let mut blocks = HashSet::from([bb]);
        while let Some(b) = pending.pop() {
            if blocks.insert(b) {
                pending.extend(preds[b].iter().copied());
            }
        }
        Some(blocks)
    }

    /// The predicate variable of the precondition of `bb`, when it is left to inference.
    fn precondition_pred_var(&self, bb: BasicBlock) -> Option<chc::PredVarId> {
        let bty = self
            .ctx
            .basic_block_ty_with_precondition(self.analysis_key(), bb);
        let fn_ty = bty.to_function_ty();
        let precondition = &fn_ty.params.raw.last()?.refinement;
        precondition
            .body
            .atoms
            .iter()
            .find_map(|atom| match atom.pred {
                chc::Pred::Var(p) => Some(p),
                _ => None,
            })
    }

    /// The facts of the precondition of `bb` besides its predicate variable (`x >= 0` of an
    /// unsigned parameter), over that variable's arguments by position.
    fn precondition_facts(&self, bb: BasicBlock) -> Vec<chc::Formula> {
        let bty = self
            .ctx
            .basic_block_ty_with_precondition(self.analysis_key(), bb);
        let fn_ty = bty.to_function_ty();
        let Some(param) = fn_ty.params.raw.last() else {
            return Vec::new();
        };
        let body = &param.refinement.body;
        let Some(pred_atom) = body
            .atoms
            .iter()
            .find(|atom| matches!(atom.pred, chc::Pred::Var(_)))
        else {
            return Vec::new();
        };
        let mut position = HashMap::new();
        for (k, arg) in pred_atom.args.iter().enumerate() {
            let at = chc::Term::var(chc::TermVarIdx::from_usize(k));
            let Some(v) = arg.as_var_or_deref_var() else {
                continue;
            };
            let value = if matches!(arg, chc::Term::BoxCurrent(_)) {
                chc::Term::box_(at)
            } else {
                at
            };
            position.insert(*v, value);
        }
        body.atoms
            .iter()
            .filter(|atom| !matches!(atom.pred, chc::Pred::Var(_)))
            .cloned()
            .map(chc::Formula::Atom)
            .chain(chc::conjuncts(&body.formula))
            .filter(|fact| fact.fv().all(|v| position.contains_key(v)))
            .map(|fact| fact.subst_var(|v| position[&v].clone()))
            .collect()
    }

    /// Hands each loop head over to the passes, which make its candidate atoms
    /// ([`chc::passes::LoopHead`]): its predicate variable, the facts of its precondition, and the
    /// conjuncts of this function's contract and of the contracts of the functions its loop calls.
    fn hand_over_loop_heads(&mut self, expected: &rty::RefinedType) {
        let fn_ty = expected.ty.as_function().unwrap().clone();
        for bb in self.body.basic_blocks.indices() {
            if bb == mir::START_BLOCK
                || self.body.basic_blocks[bb].is_cleanup
                || !analyze::basic_block::needs_own_precondition(&self.body, bb)
            {
                continue;
            }
            let Some(loop_blocks) = self.natural_loop(bb) else {
                continue;
            };
            let Some(pred) = self.precondition_pred_var(bb) else {
                continue;
            };
            tracing::debug!(?bb, ?pred, "loop head");
            let mut conjuncts = contract_conjuncts(&fn_ty, ContractSource::Enclosing);
            let mut loop_blocks: Vec<_> = loop_blocks.into_iter().collect();
            loop_blocks.sort();
            for b in loop_blocks {
                for callee in self.ctx.called_fn_tys(self.analysis_key(), b) {
                    tracing::debug!(?b, callee = %callee.display(), "contract of a callee in the loop");
                    conjuncts.extend(contract_conjuncts(callee, ContractSource::Callee));
                }
            }
            let entry_facts = if self.ctx.pass_options.wants_entry_facts() {
                self.precondition_facts(bb)
            } else {
                Vec::new()
            };
            self.ctx.push_loop_head(chc::passes::LoopHead {
                pred,
                entry_facts,
                contract_conjuncts: conjuncts,
            });
        }
    }

    /// Stops if a ghost in a parameter or the result may keep a value whose type holds itself
    /// through a `&mut`, for a trusted function, whose body is not checked.
    pub fn reject_ghost_of_own_borrow_in_signature(&self) {
        let signature = self.body.local_decls.iter().take(1 + self.body.arg_count);
        self.ctx
            .reject_ghost_of_own_borrow(signature, &self.type_builder);
    }

    /// Removes the ghosts of each `for` loop with no written invariant over a type that no ghost
    /// may keep, one that holds itself through a `&mut`: the program has no such ghost of its own.
    fn erase_for_loop_ghosts_of_own_borrow(&mut self) {
        // Without std.rs (THRUST_NO_INJECT_STD) there are no markers.
        let Some(history_marker) = self.ctx.def_ids().for_loop_history_marker() else {
            return;
        };
        let (tcx, type_builder) = (self.tcx, &self.type_builder);
        erase_for_loop_ghosts(self.ctx, &mut self.body, |iter_ty| {
            let sig = tcx
                .fn_sig(history_marker)
                .instantiate(tcx, &[iter_ty.into()]);
            let mut ghosts = sig.skip_binder().inputs().iter();
            ghosts.any(|ghost| type_builder.may_hold_ghost_of_own_borrow(*ghost))
        });
    }

    pub fn run(&mut self, expected: &rty::RefinedType) {
        let span = tracing::info_span!(
            "def",
            def = %self.tcx.def_path_str(self.local_def_id),
            def_index = self.local_def_id.local_def_index.as_u32()
        );
        let _guard = span.enter();
        let split = matches!(self.ctx.pass_options.split_jobs, Ok(Some(_)));
        let marked = analyze::splits_goals(self.tcx, self.local_def_id);
        let hoisted_block =
            analyze::selection::is_extracted_block(self.tcx, self.local_def_id.to_def_id());
        if marked && !split && !hoisted_block {
            self.tcx.dcx().span_warn(
                self.tcx.def_span(self.local_def_id),
                "`#[thrust::split_goals]` takes effect only with `THRUST_SPLIT` set",
            );
        }
        let _split_conjuncts = chc::split_conjuncts_in_body(split && marked);

        self.ctx
            .body_checks()
            .record(self.local_def_id, analyze::BodyCheck::Checked);
        self.ctx.enter_body(self.local_def_id);
        self.unelaborate_derefs();
        analyze::reconstruct_box_new::reconstruct(self.tcx, &mut self.body);
        analyze::mem_drop::replace_calls(self.tcx, &mut self.body);
        self.ctx.number_mutex_new_calls(&mut self.body);
        self.erase_for_loop_ghosts_of_own_borrow();
        self.ctx
            .reject_ghost_of_own_borrow(&self.body.local_decls, &self.type_builder);
        self.ctx
            .reject_unfollowed_guards(&self.body.local_decls, &self.type_builder);
        self.ctx.reject_split_guards(&self.body);
        self.window_reads =
            analyze::two_phase_borrow::redirect_window_reads(self.tcx, &mut self.body);
        analyze::reconstruct_slice_indexing::reconstruct(self.tcx, &mut self.body);
        self.normalize_switch_int_discriminant_order();
        analyze::block_contract::take_copy_branches(self.tcx, self.local_def_id, &mut self.body);
        analyze::field_models::check(self.tcx, &self.type_builder, &self.body);
        let move_data = self.move_data();
        self.reassign_local_mutabilities(&move_data);
        self.refine_basic_blocks(&move_data);
        let checked = self.contract_checked_by_body(expected);
        self.analyze_basic_blocks(&checked);
        self.assert_entry(expected);
        if self.ctx.pass_options.wants_loop_heads() {
            self.hand_over_loop_heads(expected);
        }
        self.ctx.exit_body();
    }
}

/// The arrays `value` of type `ty` is or refers to, each with its length: of a `&mut` both the
/// current and the final one.
fn arrays_in<'tcx, V: Clone>(
    ty: mir_ty::Ty<'tcx>,
    value: chc::Term<V>,
    arrays: &mut Vec<(mir_ty::Const<'tcx>, chc::Term<V>)>,
) {
    match ty.kind() {
        mir_ty::TyKind::Array(_, len) => arrays.push((*len, value)),
        mir_ty::TyKind::Ref(_, elem, mir_ty::Mutability::Not) => {
            arrays_in(*elem, value.box_current(), arrays)
        }
        mir_ty::TyKind::Ref(_, elem, mir_ty::Mutability::Mut) => {
            arrays_in(*elem, value.clone().mut_current(), arrays);
            arrays_in(*elem, value.mut_final(), arrays);
        }
        _ if ty.is_box() => arrays_in(ty.expect_boxed_ty(), value.box_current(), arrays),
        _ => {}
    }
}

/// A deref temporary that is not replaced: a copy of its place, which is reborrowed where it
/// is a `&mut` (`ReborrowVisitor`), as the reborrow it stands for.
fn kept_deref_temp<'tcx>(
    stmt: &mir::Statement<'tcx>,
    temp: Local,
    place: mir::Place<'tcx>,
) -> mir::StatementKind<'tcx> {
    let mir::StatementKind::Assign(assign) = &stmt.kind else {
        unreachable!()
    };
    if !matches!(assign.1, mir::Rvalue::CopyForDeref(_)) {
        unimplemented!("Box pointer {temp:?} of {place:?} used after the Box may have changed");
    }
    let rvalue = mir::Rvalue::Use(mir::Operand::Copy(place));
    mir::StatementKind::Assign(Box::new((temp.into(), rvalue)))
}

/// `uses` with the uses of each temporary of `replaced` added to those of the temporaries its
/// place goes through, transitively.
fn with_uses_through_copies<'tcx>(
    mut uses: HashMap<Local, Vec<mir::Location>>,
    replaced: &[(Local, mir::Location, mir::Place<'tcx>)],
) -> HashMap<Local, Vec<mir::Location>> {
    let mut changed = true;
    while changed {
        changed = false;
        for (child, child_def, _) in replaced {
            let child_uses = uses.get(child).cloned().unwrap_or_default();
            for (parent, _, _) in replaced {
                let parent_uses = uses.entry(*parent).or_default();
                if !parent_uses.contains(child_def) {
                    continue;
                }
                for loc in &child_uses {
                    if !parent_uses.contains(loc) {
                        parent_uses.push(*loc);
                        changed = true;
                    }
                }
            }
        }
    }
    uses
}

/// A body for a trait method that has none, from which its contract is read as that of any other
/// function: the result and the parameters are its locals, at the types of the signature, and it
/// runs nothing.
fn signature_body<'tcx>(tcx: TyCtxt<'tcx>, local_def_id: LocalDefId) -> Body<'tcx> {
    let def_id = local_def_id.to_def_id();
    let span = tcx.def_span(def_id);
    let sig = tcx.liberate_late_bound_regions(def_id, tcx.fn_sig(def_id).instantiate_identity());
    let typing_env = mir_ty::TypingEnv::post_analysis(tcx, def_id);
    let sig = tcx.normalize_erasing_regions(typing_env, sig);
    let result = std::iter::once(sig.output());
    let local_decls = result
        .chain(sig.inputs().iter().copied())
        .map(|ty| mir::LocalDecl::new(ty, span))
        .collect();
    let source_info = mir::SourceInfo::outermost(span);
    let runs_nothing = mir::Terminator {
        source_info,
        kind: mir::TerminatorKind::Unreachable,
    };
    let scope = mir::SourceScopeData {
        span,
        parent_scope: None,
        inlined: None,
        inlined_parent_scope: None,
        local_data: mir::ClearCrossCrate::Clear,
    };
    Body::new(
        mir::MirSource::item(def_id),
        IndexVec::from_elem_n(mir::BasicBlockData::new(Some(runs_nothing), false), 1),
        IndexVec::from_elem_n(scope, 1),
        local_decls,
        IndexVec::new(),
        sig.inputs().len(),
        Vec::new(),
        span,
        None,
        None,
    )
}

/// Removes the ghost state of each `for` loop whose iterator type does not implement
/// `IteratorSpec`, so that the loop is analyzed as without it. A loop whose iterator implements
/// `IteratorSpec` keeps it.
fn erase_for_loop_ghosts_without_iterator_spec<'tcx>(
    ctx: &analyze::Analyzer<'tcx>,
    body: &mut Body<'tcx>,
    local_def_id: LocalDefId,
) {
    use rustc_infer::infer::TyCtxtInferExt as _;
    use rustc_trait_selection::infer::InferCtxtExt as _;

    // Without std.rs (THRUST_NO_INJECT_STD) there are no markers.
    let Some(iterator_spec) = ctx.def_ids().iterator_spec() else {
        return;
    };
    let typing_env = mir_ty::TypingEnv::post_analysis(ctx.tcx, local_def_id.to_def_id());
    let (infcx, param_env) = ctx.tcx.infer_ctxt().build_with_typing_env(typing_env);
    erase_for_loop_ghosts(ctx, body, |iter_ty| {
        !infcx
            .type_implements_trait(iterator_spec, [iter_ty], param_env)
            .must_apply_modulo_regions()
    });
}

/// Removes the ghost state of each `for` loop at whose iterator type `is_erased` holds (`iter_old`,
/// `produced` and the history marker of `thrust-macros/src/for_loop.rs`). The locals left behind
/// get the type `()`, so that no check of the body's types finds the ghosts.
fn erase_for_loop_ghosts<'tcx>(
    ctx: &analyze::Analyzer<'tcx>,
    body: &mut Body<'tcx>,
    is_erased: impl Fn(mir_ty::Ty<'tcx>) -> bool,
) {
    let ghost_locals = rewrite_for_loop_ghost_markers(ctx, body, is_erased);
    remove_statements_defining(body, &ghost_locals);
    for local in ghost_locals {
        body.local_decls[local].ty = ctx.tcx.types.unit;
    }
}

/// Turns each `for` loop ghost marker call at an iterator type at which `is_erased` holds into a
/// goto to its target, and returns the locals the call wrote or read: the ghost locals and the
/// temporaries that carried the arguments. The call's unwind edge goes with it, so the control
/// flow graph is changed.
fn rewrite_for_loop_ghost_markers<'tcx>(
    ctx: &analyze::Analyzer<'tcx>,
    body: &mut Body<'tcx>,
    is_erased: impl Fn(mir_ty::Ty<'tcx>) -> bool,
) -> std::collections::HashSet<mir::Local> {
    let def_ids = ctx.def_ids();
    let mut ghost_locals = std::collections::HashSet::new();
    let markers = [
        def_ids.for_loop_iter_old_marker(),
        def_ids.for_loop_produced_marker(),
        def_ids.for_loop_produced_push_marker(),
        def_ids.for_loop_history_marker(),
    ];
    for data in body.basic_blocks_mut().iter_mut() {
        let Some(term) = &mut data.terminator else {
            continue;
        };
        let mir::TerminatorKind::Call {
            func,
            args,
            destination,
            target,
            ..
        } = &term.kind
        else {
            continue;
        };
        let Some((def_id, marker_args)) = func.const_fn_def() else {
            continue;
        };
        if !markers.contains(&Some(def_id)) || !is_erased(marker_args.type_at(0)) {
            continue;
        }
        ghost_locals.insert(destination.local);
        ghost_locals.extend(
            args.iter()
                .filter_map(|arg| arg.node.place())
                .map(|p| p.local),
        );
        let target = target.expect("a `for` loop ghost marker returns");
        term.kind = mir::TerminatorKind::Goto { target };
    }
    ghost_locals
}

/// Removes the assignments to `locals` and their storage markers.
fn remove_statements_defining(body: &mut Body<'_>, locals: &std::collections::HashSet<mir::Local>) {
    for data in body.basic_blocks.as_mut_preserves_cfg().iter_mut() {
        for stmt in &mut data.statements {
            let defines_ghost = match &stmt.kind {
                mir::StatementKind::Assign(assign) => locals.contains(&assign.0.local),
                mir::StatementKind::StorageLive(local) | mir::StatementKind::StorageDead(local) => {
                    locals.contains(local)
                }
                _ => false,
            };
            if defines_ghost {
                stmt.make_nop();
            }
        }
    }
}

fn location_successors(body: &Body<'_>, loc: mir::Location) -> Vec<mir::Location> {
    let data = &body.basic_blocks[loc.block];
    if loc.statement_index < data.statements.len() {
        return vec![loc.successor_within_block()];
    }
    data.terminator()
        .successors()
        .map(|bb| bb.start_location())
        .collect()
}

/// The locations of the statements and terminators that mention each local.
fn local_mentions(body: &Body<'_>) -> HashMap<Local, Vec<mir::Location>> {
    struct Visitor {
        mentions: HashMap<Local, Vec<mir::Location>>,
    }
    impl<'tcx> mir::visit::Visitor<'tcx> for Visitor {
        fn visit_local(
            &mut self,
            local: Local,
            context: mir::visit::PlaceContext,
            location: mir::Location,
        ) {
            if !matches!(context, mir::visit::PlaceContext::NonUse(_)) {
                self.mentions.entry(local).or_default().push(location);
            }
        }
    }
    let mut visitor = Visitor {
        mentions: HashMap::new(),
    };
    for (block, data) in body.basic_blocks.iter_enumerated() {
        mir::visit::Visitor::visit_basic_block_data(&mut visitor, block, data);
    }
    visitor.mentions
}

/// Whose contract a loop head's candidate atoms are read from.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ContractSource {
    /// The function the loop is in: its requires and ensures.
    Enclosing,
    /// A function the loop calls. Its arguments and result are values of one iteration, so
    /// only the conjuncts over its reference parameters are kept: what `*r` and `^r` of a
    /// reference into the loop's state satisfy (an iterator's `invariant(*self)`).
    Callee,
}

/// The conjuncts of `fn_ty`'s contract that a loop head's candidate atoms are made from.
fn contract_conjuncts(
    fn_ty: &rty::FunctionType,
    source: ContractSource,
) -> Vec<chc::passes::ContractConjunct> {
    let param_sorts: Vec<chc::Sort> = fn_ty.params.iter().map(|p| p.ty.to_sort()).collect();
    let is_reference = |sort: &chc::Sort| matches!(sort, chc::Sort::Mut(_) | chc::Sort::Box(_));
    let mut out = Vec::new();
    for (idx, param) in fn_ty.params.iter_enumerated() {
        let value_sort = param_sorts[idx.index()].clone();
        let keep = |v: &rty::RefinedTypeVar<rty::FunctionParamIdx>| match (source, v) {
            (ContractSource::Enclosing, _) => true,
            (ContractSource::Callee, rty::RefinedTypeVar::Value) => is_reference(&value_sort),
            (ContractSource::Callee, rty::RefinedTypeVar::Free(j)) => {
                is_reference(&param_sorts[j.index()])
            }
            (ContractSource::Callee, rty::RefinedTypeVar::Existential(_)) => true,
        };
        out.extend(refinement_conjuncts(
            &param.refinement,
            &value_sort,
            &param_sorts,
            &keep,
        ));
    }
    let keep = |v: &rty::RefinedTypeVar<rty::FunctionParamIdx>| match (source, v) {
        (ContractSource::Enclosing, _) => true,
        (ContractSource::Callee, rty::RefinedTypeVar::Value) => false,
        (ContractSource::Callee, rty::RefinedTypeVar::Free(j)) => {
            is_reference(&param_sorts[j.index()])
        }
        (ContractSource::Callee, rty::RefinedTypeVar::Existential(_)) => true,
    };
    out.extend(refinement_conjuncts(
        &fn_ty.ret.refinement,
        &fn_ty.ret.ty.to_sort(),
        &param_sorts,
        &keep,
    ));
    out
}

/// The conjuncts of `refinement` whose variables all pass `keep`, each with the sorts of its
/// variables. `value_sort` is the sort of the refined value, `param_sorts` those of the
/// function's parameters.
fn refinement_conjuncts(
    refinement: &rty::Refinement<rty::FunctionParamIdx>,
    value_sort: &chc::Sort,
    param_sorts: &[chc::Sort],
    keep: &dyn Fn(&rty::RefinedTypeVar<rty::FunctionParamIdx>) -> bool,
) -> Vec<chc::passes::ContractConjunct> {
    let var_sort = |v: &rty::RefinedTypeVar<rty::FunctionParamIdx>| match v {
        rty::RefinedTypeVar::Value => Some(value_sort.clone()),
        rty::RefinedTypeVar::Free(j) => param_sorts.get(j.index()).cloned(),
        rty::RefinedTypeVar::Existential(k) => refinement.existentials.get(*k).cloned(),
    };
    let body = &refinement.body;
    let conjuncts = body
        .atoms
        .iter()
        .cloned()
        .map(chc::Formula::Atom)
        .chain(chc::conjuncts(&body.formula));
    let mut out = Vec::new();
    for conjunct in conjuncts {
        if !conjunct.fv().all(keep) {
            continue;
        }
        out.push(chc::passes::ContractConjunct::new(conjunct, var_sort));
    }
    out
}

/// A written precondition of a block: the formula a loop invariant gives it, which kind of call it is, and the scope it is called in.
#[derive(Debug, Clone, Copy)]
struct WrittenPrecondition<'tcx> {
    formula_def_id: LocalDefId,
    generic_args: mir_ty::GenericArgsRef<'tcx>,
    kind: WrittenPreconditionKind,
    scope: mir::SourceScope,
    /// Conjoined at the head of a loop nested in the one whose marker it is.
    from_enclosing_loop: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum WrittenPreconditionKind {
    /// Conjoined at a loop head, how the marker says.
    LoopInvariant(InvariantMarker),
}

impl WrittenPreconditionKind {
    /// The name of the annotation in a message.
    fn what(self) -> &'static str {
        match self {
            Self::LoopInvariant(_) => "loop invariant",
        }
    }

    /// Where the variables a formula names are read, in a message.
    fn position(self) -> &'static str {
        match self {
            Self::LoopInvariant(_) => "at the loop header",
        }
    }

    /// Stops because the formula names `name`, which is no variable of the block.
    fn fatal_unresolved_name(self, tcx: mir_ty::TyCtxt<'_>, name: rustc_span::Symbol) -> ! {
        match self {
            Self::LoopInvariant(_) => {
                let hint = if matches!(name.as_str(), "iter_old" | "produced") {
                    "; in a function under `#[thrust_macros::context]`, a `for` loop's ghost \
                     history is introduced only when the invariant also names the loop's \
                     iterator as `iter` with its type"
                } else {
                    ""
                };
                tcx.dcx().fatal(format!(
                    "loop invariant refers to `{name}`, which is not a live variable at the loop header{hint}"
                ))
            }
        }
    }
}

/// The parts of a contract that are written; Thrust infers the others.
#[derive(Debug, Clone, Copy)]
struct WrittenParts {
    requires: bool,
    ensures: bool,
}

/// A place of a signature where a contract has a type's invariant.
#[derive(Debug, Clone, Copy)]
struct InvariantSite<'tcx> {
    ty: mir_ty::Ty<'tcx>,
    position: InvariantPosition,
    place: InvariantPlace,
}

#[derive(Debug, Clone, Copy)]
enum InvariantPosition {
    Param(usize),
    Result,
}

/// Which value of the position: the value itself, the current value behind a reference, or the
/// final value of a `&mut` parameter.
#[derive(Debug, Clone, Copy)]
enum InvariantPlace {
    Value,
    Current,
    MutCurrent,
    MutFinal,
}

impl<'tcx> InvariantSite<'tcx> {
    fn new(ty: mir_ty::Ty<'tcx>, position: InvariantPosition, place: InvariantPlace) -> Self {
        Self {
            ty,
            position,
            place,
        }
    }

    /// Whether the contract requires the invariant here; otherwise it ensures it.
    fn is_required(&self) -> bool {
        matches!(self.position, InvariantPosition::Param(_))
            && !matches!(self.place, InvariantPlace::MutFinal)
    }
}

fn type_invariant_atom<V>(pred: &chc::Pred, term: chc::Term<V>) -> chc::Formula<V> {
    chc::Formula::Atom(chc::Atom::new(pred.clone(), vec![term]))
}

/// Whether the borrow of the `&mut` parameter `idx` of `def_id` may outlive the call. The borrow
/// checker lets it outlive the call only if its region is named elsewhere in the signature: in
/// the result, in another parameter, in the parameter's own target, or in a `where` clause or
/// outlives bound (which makes it early-bound, as does a region of the enclosing impl), or if it
/// is `'static`. A late-bound region that occurs nowhere else is the parameter's own: no other
/// value of the signature can hold the borrow, so it ends before the call returns, and the callee
/// resolves it. An `impl Trait` or a trait object in the result may capture it, so they count too.
pub(crate) fn borrow_may_escape<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId, idx: usize) -> bool {
    let sig = tcx.liberate_late_bound_regions(def_id, tcx.fn_sig(def_id).instantiate_identity());
    let Some(param) = sig.inputs().get(idx) else {
        return true;
    };
    let mir_ty::TyKind::Ref(region, target, mir_ty::Mutability::Mut) = param.kind() else {
        return true;
    };
    if !matches!(region.kind(), mir_ty::RegionKind::ReLateParam(_)) {
        return true;
    }
    let names_region = |ty: mir_ty::Ty<'tcx>| {
        ty.walk()
            .any(|arg| arg.as_region().is_some_and(|r| r == *region))
    };
    let captures = |ty: mir_ty::Ty<'tcx>| {
        ty.walk().any(|arg| {
            arg.as_type().is_some_and(|ty| {
                matches!(
                    ty.kind(),
                    mir_ty::TyKind::Alias(mir_ty::AliasTyKind::Opaque, _)
                        | mir_ty::TyKind::Dynamic(..)
                )
            })
        })
    };
    names_region(*target)
        || names_region(sig.output())
        || captures(sig.output())
        || sig
            .inputs()
            .iter()
            .enumerate()
            .any(|(other, ty)| other != idx && names_region(*ty))
}

/// The type a parameter of a spec closure (`invariant!`, `proof_assert!`, `assume!`, `ghost!`) is
/// written with, from the type of the formula function's parameter: `thrust_macros` gives a
/// parameter written `x: T` the type `<T as Model>::Ty`, and one written `x: &str` the type
/// `NoModel` (`thrust-macros/src/formula_fn_type_lowering.rs`).
pub(crate) fn spec_param_written_ty<'tcx>(
    ctx: &analyze::Analyzer<'tcx>,
    input_ty: mir_ty::Ty<'tcx>,
) -> mir_ty::Ty<'tcx> {
    match input_ty.kind() {
        mir_ty::Alias(mir_ty::AliasTyKind::Projection, alias)
            if Some(alias.def_id) == ctx.def_ids().model_ty() =>
        {
            alias.args.type_at(0)
        }
        mir_ty::TyKind::Adt(adt, _)
            if analyze::annot::has_thrust_attr(
                ctx.tcx(),
                adt.did(),
                &analyze::annot::no_model_path(),
            ) =>
        {
            mir_ty::Ty::new_imm_ref(
                ctx.tcx(),
                ctx.tcx().lifetimes.re_erased,
                ctx.tcx().types.str_,
            )
        }
        _ => panic!("spec closure parameter of unexpected type {input_ty:?}"),
    }
}

/// `written`, the type a spec closure's parameter is written with, and `actual`, the type of the
/// variable it names, as they are compared ([`spec_param_compared_ty`]), when they differ.
pub(crate) fn spec_param_mismatch<'tcx>(
    ctx: &analyze::Analyzer<'tcx>,
    owner: LocalDefId,
    written: mir_ty::Ty<'tcx>,
    actual: mir_ty::Ty<'tcx>,
) -> Option<(mir_ty::Ty<'tcx>, mir_ty::Ty<'tcx>)> {
    let written = spec_param_compared_ty(ctx, owner, written);
    let actual = spec_param_compared_ty(ctx, owner, actual);
    (written != actual).then_some((written, actual))
}

/// `ty` in `owner` as it is compared with the type written in a spec closure, where `thrust_macros` has
/// replaced each trait object with `Dyn` and wrapped each closure type parameter `F` in
/// `Closure<F>`: normalized, without lifetimes, with trait objects as `Dyn` and `Closure<F>`
/// as `F`.
pub(crate) fn spec_param_compared_ty<'tcx>(
    ctx: &analyze::Analyzer<'tcx>,
    owner: LocalDefId,
    ty: mir_ty::Ty<'tcx>,
) -> mir_ty::Ty<'tcx> {
    use mir_ty::TypeFoldable as _;

    struct SpecParamView<'tcx> {
        tcx: TyCtxt<'tcx>,
        closure_model: Option<DefId>,
        dyn_model: Option<DefId>,
    }

    impl<'tcx> mir_ty::TypeFolder<TyCtxt<'tcx>> for SpecParamView<'tcx> {
        fn cx(&self) -> TyCtxt<'tcx> {
            self.tcx
        }

        fn fold_ty(&mut self, ty: mir_ty::Ty<'tcx>) -> mir_ty::Ty<'tcx> {
            use mir_ty::TypeSuperFoldable as _;
            match ty.kind() {
                mir_ty::TyKind::Adt(adt, args) if Some(adt.did()) == self.closure_model => {
                    args.type_at(0).fold_with(self)
                }
                mir_ty::TyKind::Dynamic(..) => {
                    let dyn_model = self.dyn_model.expect("trait object without `Dyn`");
                    mir_ty::Ty::new_adt(
                        self.tcx,
                        self.tcx.adt_def(dyn_model),
                        mir_ty::List::empty(),
                    )
                }
                _ => ty.super_fold_with(self),
            }
        }
    }

    let typing_env = mir_ty::TypingEnv::post_analysis(ctx.tcx(), owner);
    let ty = ctx
        .tcx()
        .try_normalize_erasing_regions(typing_env, ty)
        .unwrap_or_else(|_| ctx.tcx().erase_regions(ty));
    ty.fold_with(&mut SpecParamView {
        tcx: ctx.tcx(),
        closure_model: ctx.def_ids().closure_model(),
        dyn_model: ctx.def_ids().dyn_model(),
    })
}

/// The formula functions [`Analyzer::precompute_named_fn_contracts`] has read: those on the
/// current path of calls, and those done at their arguments.
#[derive(Default)]
struct NamedContractWalk<'tcx> {
    path: Vec<LocalDefId>,
    done: std::collections::HashSet<(LocalDefId, mir_ty::GenericArgsRef<'tcx>)>,
}

/// The function items a formula function names in `pre!`/`post!`, and those it calls.
type FnItems<'tcx> = (
    Vec<(DefId, mir_ty::GenericArgsRef<'tcx>)>,
    Vec<(DefId, mir_ty::GenericArgsRef<'tcx>)>,
);
