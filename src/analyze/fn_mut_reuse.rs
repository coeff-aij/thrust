//! Reusing the generic analysis of a def at an instance whose type arguments are `FnMut`
//! closures, and the obligations that reuse records.

use std::cell::{OnceCell, RefCell};
use std::collections::HashSet;
use std::rc::Rc;

use rustc_index::IndexVec;
use rustc_middle::mir;
use rustc_middle::ty::{self as mir_ty, TyCtxt};
use rustc_span::def_id::{DefId, LocalDefId};

use crate::analyze::{self, closure_hist_inv, Analyzer};
use crate::chc;
use crate::rty;

/// What the reuse of generic analyses at `FnMut` instances records in the [`Analyzer`].
#[derive(Clone, Default)]
pub(super) struct FnMutReuse {
    /// The clauses [`closure_hist_inv::instance_obligations`] gave for the instances at an `FnMut`
    /// closure that use a generic def's contract as instantiated: the `hist_inv!` laws and the
    /// precondition clauses, pushed by [`Analyzer::emit_fn_mut_instance_obligations`].
    fn_mut_instance_obligations: Rc<RefCell<FnMutInstanceObligations>>,
    /// See [`Analyzer::record_hist_inv_param`].
    hist_inv_params: Rc<RefCell<HashSet<DefId>>>,
    /// See [`Analyzer::record_hist_inv_specified_params`].
    hist_inv_specified_params: Rc<RefCell<HashSet<DefId>>>,
    /// The local fn-like defs with an `FnMut`-bounded type parameter, recorded with
    /// [`FnMutReuse::hist_inv_specified_params`].
    fn_mut_bounded_defs: Rc<RefCell<Vec<DefId>>>,
    /// See [`Analyzer::record_once_post_param`].
    once_post_params: Rc<RefCell<HashSet<DefId>>>,
    /// See [`Analyzer::params_resolved_at_drops`].
    params_resolved_at_drops: Rc<RefCell<HashSet<DefId>>>,
    /// See [`Analyzer::closure_contract_readers`].
    closure_contract_readers: Rc<OnceCell<ClosureContractReaders>>,
}

/// The items whose definitions read a closure's contract (`pre!`, `post!` or `hist_inv!`), and
/// those that read `hist_inv!`, through the predicates they call.
struct ClosureContractReaders {
    contract: HashSet<DefId>,
    hist_inv: HashSet<DefId>,
}

/// See [`Analyzer::reuse_fn_mut_generic`].
#[derive(Default)]
struct FnMutInstanceObligations {
    laws: Vec<chc::Clause>,
    pre: Vec<chc::Clause>,
    /// The defs an instance has used the contract of as instantiated.
    reused: HashSet<DefId>,
}

/// The type parameters in scope of `def_id` (its own or an enclosing item's) bounded by `FnMut`.
pub fn fn_mut_bounded_params(tcx: TyCtxt<'_>, def_id: DefId) -> Vec<DefId> {
    closure_bounded_params(tcx, def_id, |kind| kind == mir_ty::ClosureKind::FnMut)
}

/// The type parameters in scope of `def_id` whose closure bound, the one their calls go through
/// ([`analyze::closure_param_bound`]), is of a kind that `kind` accepts.
fn closure_bounded_params(
    tcx: TyCtxt<'_>,
    def_id: DefId,
    kind: impl Fn(mir_ty::ClosureKind) -> bool,
) -> Vec<DefId> {
    let param_env = tcx.param_env(def_id);
    mir_ty::GenericArgs::identity_for_item(tcx, def_id)
        .types()
        .filter_map(|ty| {
            let mir_ty::TyKind::Param(param) = ty.kind() else {
                return None;
            };
            let (bound, _) = analyze::closure_param_bound(tcx, param_env, *param)?;
            kind(bound).then(|| tcx.generics_of(def_id).type_param(*param, tcx).def_id)
        })
        .collect()
}

/// Whether a type argument contains a closure of kind `FnMut`.
pub(super) fn has_fn_mut_closure(generic_args: mir_ty::GenericArgsRef<'_>) -> bool {
    generic_args.types().any(|ty| {
        ty.walk().any(|arg| {
            arg.as_type().is_some_and(|ty| match ty.kind() {
                mir_ty::TyKind::Closure(_, args) => {
                    args.as_closure().kind() == mir_ty::ClosureKind::FnMut
                }
                _ => false,
            })
        })
    })
}

impl<'tcx> Analyzer<'tcx> {
    /// Whether an instance of the generic def `def_id` at `generic_args`, which has an `FnMut`
    /// closure among them or is an instance of an `FnMut`-bounded def, can use its contract as
    /// instantiated rather than analyzing the body again. The generic analysis stands for the
    /// instance once the closures obey what it assumed of their type parameters; those
    /// obligations are recorded here. It requires:
    ///
    /// - the def, if `FnMut`-bounded, to be hist_inv-specified ([`Analyzer::is_hist_inv_specified`]);
    /// - every `FnMut`-bounded def that a closure among the type arguments reaches through the
    ///   trait bounds of its parameter ([`Analyzer::fn_mut_defs_reached_by_bounds`]) to be
    ///   hist_inv-specified;
    /// - each type argument that nests an `FnMut` closure (`Map<Range, F>` given to `collect`) to
    ///   nest it in ADTs only, at a parameter the callee does not call as a closure, and every
    ///   `FnMut`-bounded def reachable through them ([`Analyzer::fn_mut_defs_reached_through`])
    ///   to be hist_inv-specified. Those defs then have
    ///   their own generic analysis emitted, so no def verified per instance is reached only
    ///   through this instance;
    /// - no unknown named by the contract itself, a known contract for each closure, and a
    ///   precondition of each closure whose unknowns, if any, are conjuncts of it
    ///   ([`closure_hist_inv::instance_obligations`]).
    pub(super) fn reuse_fn_mut_generic(
        &mut self,
        def_id: DefId,
        expected: &rty::RefinedType,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        caller_def_id: DefId,
    ) -> bool {
        let callee_bounded = fn_mut_bounded_params(self.tcx, def_id);
        if !callee_bounded.is_empty() && !self.is_hist_inv_specified(def_id) {
            return false;
        }
        let mut reached = Vec::new();
        for (idx, arg) in generic_args.iter().enumerate() {
            let Some(ty) = arg.as_type() else {
                continue;
            };
            if !has_fn_mut_closure(self.tcx.mk_args(&[arg])) {
                continue;
            }
            let defs = if matches!(ty.kind(), mir_ty::TyKind::Closure(..)) {
                self.fn_mut_defs_reached_by_bounds(def_id, idx)
            } else {
                let param = self.tcx.generics_of(def_id).param_at(idx, self.tcx).def_id;
                if closure_bounded_params(self.tcx, def_id, |_| true).contains(&param) {
                    tracing::info!(
                        ?ty,
                        "FnMut instance analyzed again: closure nested in a type the callee calls"
                    );
                    return false;
                }
                let Some(defs) = self.fn_mut_defs_reached_through(ty) else {
                    tracing::info!(
                        ?ty,
                        "FnMut instance analyzed again: closure nested in a type other than an ADT"
                    );
                    return false;
                };
                defs
            };
            if let Some(def) = defs
                .iter()
                .find(|def| !self.stands_for_reused_instance(**def))
            {
                tracing::info!(
                    ?ty,
                    ?def,
                    "FnMut instance analyzed again: a reachable FnMut-bounded def is verified per instance"
                );
                return false;
            }
            reached.extend(defs);
        }
        // An unknown the contract names itself is defined by the callee's body, analyzed at
        // the instance. An unknown of a closure's inferred contract, reached through a predicate
        // instance at the closure, is defined by the closure's own body; the contract places it
        // as at a re-analyzed instance, whose call site reads the same instantiated contract.
        // A predicate instance not defined yet still counts, as for any other instance.
        let closure_unknowns = self.closure_contract_unknowns(generic_args, caller_def_id);
        if self.may_have_pred_var_except(expected, generic_args, caller_def_id, &closure_unknowns) {
            tracing::info!(
                ?generic_args,
                "FnMut instance analyzed again: unknowns reachable"
            );
            return false;
        }
        let closures: Vec<_> = generic_args
            .types()
            .flat_map(|ty| ty.walk())
            .filter_map(|arg| arg.as_type())
            .filter(|ty| match ty.kind() {
                mir_ty::TyKind::Closure(_, args) => {
                    args.as_closure().kind() == mir_ty::ClosureKind::FnMut
                }
                _ => false,
            })
            .collect();
        let mut obligations = Vec::new();
        for closure_ty in closures {
            let mir_ty::TyKind::Closure(def_id, args) = closure_ty.kind() else {
                unreachable!()
            };
            let parent_args = self.tcx.mk_args(args.as_closure().parent_args());
            let Some(contract) =
                self.known_function_ty_with_args(*def_id, parent_args, caller_def_id)
            else {
                tracing::info!(
                    ?closure_ty,
                    "FnMut instance analyzed again: closure contract unknown"
                );
                return false;
            };
            let Some(clauses) =
                closure_hist_inv::instance_obligations(closure_ty, &contract, &|from, to| {
                    self.closure_hist_inv_definition(
                        closure_ty,
                        &contract.params[rty::FunctionParamIdx::from_usize(0)]
                            .ty
                            .to_sort()
                            .deref(),
                        from,
                        to,
                    )
                })
            else {
                tracing::info!(
                    ?closure_ty,
                    "FnMut instance analyzed again: precondition unknown"
                );
                return false;
            };
            obligations.push(clauses);
        }
        tracing::info!(?generic_args, "FnMut instance reuses the generic analysis");
        let mut pending = self.fn_mut_reuse.fn_mut_instance_obligations.borrow_mut();
        if !callee_bounded.is_empty() {
            pending.reused.insert(def_id);
        }
        pending.reused.extend(reached);
        for (laws, pre) in obligations {
            pending.laws.extend(laws);
            pending.pre.extend(pre);
        }
        true
    }

    /// The unknowns of the contracts, left to inference, of the closures among `generic_args`.
    /// Each closure's own body is checked against its contract, which defines them.
    fn closure_contract_unknowns(
        &self,
        generic_args: mir_ty::GenericArgsRef<'tcx>,
        caller_def_id: DefId,
    ) -> HashSet<chc::PredVarId> {
        let mut unknowns = HashSet::new();
        for ty in generic_args.types().flat_map(|ty| ty.walk()) {
            let Some(mir_ty::TyKind::Closure(closure_def_id, closure_args)) =
                ty.as_type().map(|ty| ty.kind())
            else {
                continue;
            };
            let Some(fn_ty) = self.known_function_ty_with_args(
                *closure_def_id,
                self.tcx.mk_args(closure_args.as_closure().parent_args()),
                caller_def_id,
            ) else {
                continue;
            };
            rty::RefinedType::<rty::Closed>::unrefined(fn_ty.into()).any_pred(&mut |pred| {
                if let chc::Pred::Var(id) = pred {
                    unknowns.insert(*id);
                }
                false
            });
        }
        unknowns
    }

    /// Whether the generic analysis or contract of `def`, reached through an instance that reuses
    /// a generic def, stands for that instance. A def whose body Thrust analyzes must be
    /// hist_inv-specified, or it is verified per instance (D34). A def whose body it never
    /// analyzes (an extern spec, a trusted fn, an item of the injected `std.rs`) has its written
    /// contract only, which must read the closure's behaviour, if at all, together with
    /// `hist_inv!`, as Creusot's specifications of std's adapters do (`map_inv.rs`).
    ///
    /// For such a def the test is syntactic: which items reach `pre!`/`post!` and `hist_inv!`
    /// through the HIR ([`Analyzer::closure_contract_readers`]).
    /// [`Analyzer::is_hist_inv_specified`] is decided from the parameters a translated contract
    /// relates by `hist_inv!`, and `std.rs` states its adapters' contracts through predicates of
    /// its spec traits (`IteratorSpec` of
    /// `Map<I, F>`), which read `hist_inv!` in their bodies and are never translated at the
    /// def's own `F`, so it never holds of them. With no body analyzed there is no generic
    /// analysis whose assumptions an instance must meet; what matters is only whether the written
    /// contract says something of the closure that holds per instance alone, which a read of the
    /// specification's text answers without translating it.
    fn stands_for_reused_instance(&self, def: DefId) -> bool {
        if self.is_hist_inv_specified(def) {
            return true;
        }
        let unanalyzed = crate::analyze::annot::has_thrust_attr(
            self.tcx,
            def,
            &crate::analyze::annot::extern_spec_fn_path(),
        ) || crate::analyze::is_trusted(self.tcx, def)
            || def
                .as_local()
                .is_some_and(|local| crate::analyze::is_injected_std(self.tcx, local));
        if !unanalyzed {
            return false;
        }
        let readers = self.closure_contract_readers();
        !readers.contract.contains(&def) || readers.hist_inv.contains(&def)
    }

    /// The items of the crate that read a closure's contract, and those that read `hist_inv!`,
    /// computed once.
    fn closure_contract_readers(&self) -> &ClosureContractReaders {
        self.fn_mut_reuse.closure_contract_readers.get_or_init(|| {
            let readers = |fns: &[Option<DefId>]| {
                let seeds = fns.iter().flatten().copied().collect();
                super::derived_pred::dependency::dependent_items(self.tcx, &seeds)
            };
            let hist_inv = self.def_ids.closure_hist_inv();
            ClosureContractReaders {
                contract: readers(&[
                    self.def_ids.closure_precondition(),
                    self.def_ids.closure_postcondition(),
                    hist_inv,
                ]),
                hist_inv: readers(&[hist_inv]),
            }
        })
    }

    /// Whether `def_id` is `FnMut`-bounded and can be analyzed at `args`, used from `caller_def_id`:
    /// each function among them has a contract, which the closure of a trusted function, a function
    /// pointer, a `dyn Fn`, a constructor or a std function without a specification has not, and
    /// the types of the signature there have a `Model`. Where it cannot, its analysis over its
    /// type parameters stands for the instance, as for one that reuses the contract.
    pub(super) fn fn_mut_bounded_has_ty_at(
        &self,
        def_id: DefId,
        args: mir_ty::GenericArgsRef<'tcx>,
        caller_def_id: DefId,
    ) -> bool {
        if fn_mut_bounded_params(self.tcx, def_id).is_empty() {
            return false;
        }
        if args
            .types()
            .any(|ty| self.holds_fn_without_contract(ty, caller_def_id))
        {
            return false;
        }
        let type_builder = self.type_builder(self.def_ids(), caller_def_id);
        let sig = self.tcx.fn_sig(def_id).instantiate_identity();
        let sig = self.tcx.instantiate_bound_regions_with_erased(sig);
        let sig_types = sig.inputs_and_output.iter();
        args.types()
            .chain(sig_types.map(|ty| type_builder.instantiate(ty, args)))
            .all(|ty| type_builder.build_if_supported(ty).is_some())
    }

    /// Whether `ty`, used from `caller_def_id`, is or holds a type of functions of which Thrust has
    /// no contract.
    fn holds_fn_without_contract(&self, ty: mir_ty::Ty<'tcx>, caller_def_id: DefId) -> bool {
        let has_contract = |def_id, args| {
            self.applying_contract(def_id, args, caller_def_id)
                .is_some()
        };
        let mut parts = ty.walk();
        while let Some(part) = parts.next() {
            let Some(part) = part.as_type() else {
                continue;
            };
            let without_contract = match *part.kind() {
                mir_ty::TyKind::Closure(def_id, args) => {
                    // Its arguments hold its signature, as a function pointer.
                    parts.skip_current_subtree();
                    !has_contract(def_id, self.tcx.mk_args(args.as_closure().parent_args()))
                }
                mir_ty::TyKind::FnDef(def_id, args) => {
                    let typing_env = mir_ty::TypingEnv::post_analysis(self.tcx, caller_def_id);
                    // A trait method at a type parameter has the trait's contract, or accepts
                    // every argument.
                    mir_ty::Instance::try_resolve(self.tcx, typing_env, def_id, args)
                        .ok()
                        .flatten()
                        .is_some_and(|instance| {
                            !has_contract(def_id, args)
                                && !has_contract(instance.def_id(), instance.args)
                        })
                }
                mir_ty::TyKind::FnPtr(..) => true,
                mir_ty::TyKind::Dynamic(bounds, ..) => bounds
                    .principal_def_id()
                    .is_some_and(|bound| self.tcx.fn_trait_kind_from_def_id(bound).is_some()),
                _ => false,
            };
            if without_contract {
                return true;
            }
        }
        false
    }

    /// Records that an instance of the `FnMut`-bounded def `def_id` uses its analysis over its type
    /// parameters, which is then emitted ([`Analyzer::has_reused_instance`]).
    pub(super) fn record_fn_mut_generic_reused(&self, def_id: DefId) {
        self.fn_mut_reuse
            .fn_mut_instance_obligations
            .borrow_mut()
            .reused
            .insert(def_id);
    }

    /// Records as reused, for a call of the trait method `def_id` at a type parameter, each local
    /// impl's method of it whose own type parameters carry an `FnMut` bound: the call fixes them
    /// at an instance that the analysis of a reused caller does not reach, the closure among them
    /// being a type of that caller (`t.apply(|x| ..)` in `gen<T: Ap>`). A bound of the impl's
    /// own parameters is fixed by `Self`; the instance a dispatched call resolves to is analyzed
    /// where the reused caller's instance is checked (`Analyzer::check_contract_read`).
    pub fn record_dispatched_fn_mut_impls(&self, def_id: DefId) {
        let Some(trait_def_id) = self.tcx.trait_of_assoc(def_id) else {
            return;
        };
        // The trait's default body runs for an impl that does not override the method.
        if self.has_own_fn_mut_bound(def_id) {
            self.record_fn_mut_generic_reused(def_id);
        }
        for &impl_def_id in self.tcx.local_trait_impls(trait_def_id) {
            let ids = self.tcx.impl_item_implementor_ids(impl_def_id.to_def_id());
            let Some(&method) = ids.get(&def_id) else {
                continue;
            };
            if self.has_own_fn_mut_bound(method) {
                self.record_fn_mut_generic_reused(method);
            }
        }
    }

    /// Whether one of `def_id`'s own type parameters, not its impl's or trait's, is
    /// `FnMut`-bounded.
    pub(super) fn has_own_fn_mut_bound(&self, def_id: DefId) -> bool {
        fn_mut_bounded_params(self.tcx, def_id)
            .iter()
            .any(|param| self.tcx.parent(*param) == def_id)
    }

    /// The local `FnMut`-bounded defs a closure given as the type argument at `idx` of `def_id`
    /// can reach through the trait bounds that name that parameter: the items of the local impls
    /// of those traits and their supertraits (`impl<F: FnMut()> Tr for F`). A body reaches the
    /// closure's type otherwise only by calling it, which the instance obligations cover.
    ///
    /// Only bounds whose self type names the parameter are read: a bound `U: Tr<T>` names the
    /// closure at `T` as a trait argument, and `impl<F: FnMut()> Tr<F> for S` is not found here.
    /// What keeps that sound is `Analyzer::check_contract_read`, which analyzes the impl
    /// method a call through the bound dispatches to at the instance, where the reused instance
    /// is checked; this check only chooses reuse for the impls it does find.
    fn fn_mut_defs_reached_by_bounds(&self, def_id: DefId, idx: usize) -> Vec<DefId> {
        let param = self.tcx.generics_of(def_id).param_at(idx, self.tcx);
        let param_arg = self.tcx.mk_param_from_def(param);
        let traits: HashSet<DefId> = self
            .tcx
            .predicates_of(def_id)
            .instantiate_identity(self.tcx)
            .predicates
            .iter()
            .filter_map(|clause| clause.as_trait_clause())
            .map(|pred| pred.skip_binder().trait_ref)
            .filter(|trait_ref| trait_ref.self_ty().walk().any(|arg| arg == param_arg))
            .flat_map(|trait_ref| {
                rustc_trait_selection::traits::supertrait_def_ids(self.tcx, trait_ref.def_id)
            })
            .collect();
        self.fn_mut_reuse
            .fn_mut_bounded_defs
            .borrow()
            .iter()
            .copied()
            .filter(|def| {
                self.enclosing_impl(*def)
                    .and_then(|impl_did| self.tcx.impl_trait_ref(impl_did))
                    .is_some_and(|trait_ref| traits.contains(&trait_ref.skip_binder().def_id))
            })
            .collect()
    }

    /// The local `FnMut`-bounded defs an `FnMut` closure nested in `ty` can reach as the value of
    /// one of their type parameters: the items (and the closures in them) of the local impls
    /// that name an ADT on the path from `ty` to the closure ([`Analyzer::enclosing_impl`]), and
    /// the extern specs whose signature names one (`Iterator::map`'s, which makes a `Map`). The
    /// predicates among them (and the closures in them) are left out: they are definitions,
    /// never analyzed, and read the closure only through its contract and `hist_inv!`, as the
    /// instance obligations check.
    /// `None` if the path passes through anything but an ADT.
    ///
    /// A generic body receives the closure only inside such an ADT, so it reaches the closure's
    /// type only through the ADT's impls; any other call it makes at the closure's type is made
    /// at its own type parameters and is analyzed within its own generic analysis. The impls of a
    /// std ADT outside this crate are std's, whose contracts are the extern specs of `std.rs` and
    /// its impls of the spec traits (`IteratorSpec for Map<I, F>`), local items both.
    fn fn_mut_defs_reached_through(&self, ty: mir_ty::Ty<'tcx>) -> Option<Vec<DefId>> {
        let mut adts = Vec::new();
        if !self.collect_adts_to_fn_mut_closures(ty, &mut adts) {
            return None;
        }
        let names_adt = |ty: mir_ty::Ty<'tcx>| {
            ty.walk().any(|arg| {
                arg.as_type().is_some_and(|ty| {
                    matches!(ty.kind(), mir_ty::TyKind::Adt(adt, _) if adts.contains(&adt.did()))
                })
            })
        };
        let has_attr = |def: DefId, path: [rustc_span::Symbol; 2]| {
            crate::analyze::annot::has_thrust_attr(self.tcx, def, &path)
        };
        let defs = self
            .fn_mut_reuse
            .fn_mut_bounded_defs
            .borrow()
            .iter()
            .copied()
            .filter(|def| {
                let root = self.tcx.typeck_root_def_id(*def);
                !has_attr(root, crate::analyze::annot::predicate_path())
                    && !has_attr(root, crate::analyze::annot::formula_fn_path())
            })
            .filter(|def| {
                let Some(impl_did) = self.enclosing_impl(*def) else {
                    return has_attr(*def, crate::analyze::annot::extern_spec_fn_path())
                        && self
                            .tcx
                            .fn_sig(*def)
                            .instantiate_identity()
                            .skip_binder()
                            .inputs_and_output
                            .iter()
                            .any(names_adt);
                };
                let self_ty = self.tcx.type_of(impl_did).instantiate_identity();
                let trait_args_name_adt = self
                    .tcx
                    .impl_trait_ref(impl_did)
                    .is_some_and(|tr| tr.instantiate_identity().args.types().any(names_adt));
                names_adt(self_ty) || trait_args_name_adt
            })
            .collect();
        Some(defs)
    }

    /// Collects the ADTs on the paths from `ty` to the `FnMut` closures in it; false if such a
    /// path passes through a type other than an ADT.
    fn collect_adts_to_fn_mut_closures(&self, ty: mir_ty::Ty<'tcx>, adts: &mut Vec<DefId>) -> bool {
        if !has_fn_mut_closure(self.tcx.mk_args(&[ty.into()])) {
            return true;
        }
        match ty.kind() {
            mir_ty::TyKind::Closure(..) => true,
            mir_ty::TyKind::Adt(adt, args) => {
                adts.push(adt.did());
                args.types()
                    .all(|ty| self.collect_adts_to_fn_mut_closures(ty, adts))
            }
            _ => false,
        }
    }

    /// The impl whose type parameters `def_id` shares: that of an associated fn, or of the fn a
    /// closure is in. A fn item nested in a body has generics of its own and no such impl; it is
    /// called only from that body, at the body's type parameters.
    fn enclosing_impl(&self, def_id: DefId) -> Option<DefId> {
        let mut cursor = def_id;
        while let Some(parent) = self.tcx.generics_of(cursor).parent {
            if matches!(
                self.tcx.def_kind(parent),
                rustc_hir::def::DefKind::Impl { .. }
            ) {
                return Some(parent);
            }
            cursor = parent;
        }
        None
    }

    /// Pushes the obligations of [`Analyzer::reuse_fn_mut_generic`]: the precondition clauses
    /// always, the `hist_inv!` law clauses when some analysis assumed the laws of a closure type
    /// parameter's relation. That is coarser than tracking which instance reaches which
    /// relation, and only adds checks.
    pub fn emit_fn_mut_instance_obligations(&mut self) {
        let mut pending = self.fn_mut_reuse.fn_mut_instance_obligations.borrow_mut();
        let laws = std::mem::take(&mut pending.laws);
        let pre = std::mem::take(&mut pending.pre);
        let mut system = self.system.borrow_mut();
        let laws_assumed = system.forall_preds().any(|pred| {
            pred.inner().starts_with("q_hist_inv_") && !system.laws_of(pred).is_empty()
        });
        let clauses = if laws_assumed { laws } else { Vec::new() };
        for clause in clauses.into_iter().chain(pre) {
            system.push_clause(clause);
        }
    }

    /// Records that a specification uses the `hist_inv!` relation of the closure type parameter
    /// `param`, in whichever function.
    pub fn record_hist_inv_param(&self, param: DefId) {
        self.fn_mut_reuse.hist_inv_params.borrow_mut().insert(param);
    }

    /// Takes the type parameters whose `hist_inv!` relation the specifications use
    /// ([`Analyzer::record_hist_inv_param`]), once every contract and predicate definition has been
    /// translated. Taken once, after refinement, so the choice below does not depend on the order
    /// bodies are analyzed in.
    pub fn record_hist_inv_specified_params(&mut self, defs: impl Iterator<Item = LocalDefId>) {
        let mut fn_mut_bounded_defs = Vec::new();
        for def in defs {
            let params = fn_mut_bounded_params(self.tcx, def.to_def_id());
            if self.tcx.def_kind(def).is_fn_like() && !params.is_empty() {
                fn_mut_bounded_defs.push(def.to_def_id());
            }
        }
        *self.fn_mut_reuse.params_resolved_at_drops.borrow_mut() =
            self.fn_mut_reuse.once_post_params.borrow().clone();
        *self.fn_mut_reuse.hist_inv_specified_params.borrow_mut() =
            self.fn_mut_reuse.hist_inv_params.borrow().clone();
        *self.fn_mut_reuse.fn_mut_bounded_defs.borrow_mut() = fn_mut_bounded_defs;
    }

    /// Whether `def_id` has an `FnMut`-bounded type parameter and each of them is one whose
    /// `hist_inv!` relation the specifications use. Only such a def's instances at concrete
    /// closures may use its generic analysis ([`Analyzer::reuse_fn_mut_generic`]); any other
    /// `FnMut`-bounded def is verified per instance (D34).
    pub fn is_hist_inv_specified(&self, def_id: DefId) -> bool {
        let params = fn_mut_bounded_params(self.tcx, def_id);
        let specified = self.fn_mut_reuse.hist_inv_specified_params.borrow();
        !params.is_empty() && params.iter().all(|param| specified.contains(param))
    }

    /// Records that a specification states `post!` of a state of the `FnMut`-bounded type
    /// parameter `param` held as a value. That call ends in a final state the call drops, whose
    /// resolution is opaque at the type parameter
    /// ([`crate::refine::TypeBuilder::closure_resolve_pred`]). Only the records made while the
    /// written contracts are translated count: [`Analyzer::params_resolved_at_drops`] reads a
    /// snapshot taken before any body is analyzed.
    pub fn record_once_post_param(&self, param: DefId) {
        self.fn_mut_reuse
            .once_post_params
            .borrow_mut()
            .insert(param);
    }

    /// The closure type parameters among the types of `local_decls` whose values a body resolves
    /// by their opaque resolution where it drops them: those of which the written contracts,
    /// translated before any body is analyzed, state `post!` of a state held as a value, which
    /// needs that resolution. Taken then, so the choice does not depend on the order bodies are
    /// analyzed in; a body that assumes nothing at a drop only knows less. `local_decls` are those
    /// of the body as analyzed, instantiated at the analysis' owner, whose generics
    /// `type_builder` indexes.
    pub fn params_resolved_at_drops(
        &self,
        type_builder: &crate::refine::TypeBuilder<'tcx>,
        local_decls: &IndexVec<mir::Local, mir::LocalDecl<'tcx>>,
    ) -> HashSet<mir_ty::ParamTy> {
        let resolved = self.fn_mut_reuse.params_resolved_at_drops.borrow();
        local_decls
            .iter()
            .flat_map(|decl| decl.ty.walk())
            .filter_map(|arg| match arg.as_type()?.kind() {
                mir_ty::TyKind::Param(param) => Some(*param),
                _ => None,
            })
            .filter(|param| resolved.contains(&type_builder.param_def_id(param)))
            .collect()
    }

    /// Whether an instance has used the contract of `local_def_id` as instantiated, so its
    /// generic analysis stands for that instance and must be emitted.
    pub fn has_reused_instance(&self, local_def_id: LocalDefId) -> bool {
        self.fn_mut_reuse
            .fn_mut_instance_obligations
            .borrow()
            .reused
            .contains(&local_def_id.to_def_id())
    }
}
