//! Reusing the generic analysis of a def at an instance whose type arguments are `FnMut`
//! closures, and the obligations that reuse records.

use std::cell::RefCell;
use std::collections::HashSet;
use std::rc::Rc;

use rustc_index::IndexVec;
use rustc_middle::mir;
use rustc_middle::ty::{self as mir_ty, TyCtxt};
use rustc_span::def_id::DefId;

use crate::analyze::{closure_hist_inv, Analyzer};
use crate::chc;
use crate::rty;

/// What the reuse of generic analyses at `FnMut` instances records in the [`Analyzer`].
#[derive(Clone, Default)]
pub(super) struct FnMutReuse {
    /// The clauses [`closure_hist_inv::instance_obligations`] gave for the instances at an `FnMut`
    /// closure that use a generic def's contract as instantiated: the `hist_inv!` laws and the
    /// precondition clauses, pushed by [`Analyzer::emit_fn_mut_instance_obligations`].
    fn_mut_instance_obligations: Rc<RefCell<FnMutInstanceObligations>>,
    /// See [`Analyzer::record_once_post_param`].
    once_post_params: Rc<RefCell<HashSet<DefId>>>,
    /// See [`Analyzer::params_resolved_at_drops`].
    params_resolved_at_drops: Rc<RefCell<HashSet<DefId>>>,
}

/// See [`Analyzer::reuse_fn_mut_generic`].
#[derive(Default)]
struct FnMutInstanceObligations {
    laws: Vec<chc::Clause>,
    pre: Vec<chc::Clause>,
}

/// The type parameters in scope of `def_id` bounded by a closure trait.
fn closure_bounded_params(tcx: TyCtxt<'_>, def_id: DefId) -> Vec<DefId> {
    let generics = tcx.generics_of(def_id);
    let predicates = tcx.predicates_of(def_id).instantiate_identity(tcx);
    predicates
        .predicates
        .iter()
        .filter_map(|clause| {
            let trait_ref = clause.as_trait_clause()?.skip_binder().trait_ref;
            tcx.fn_trait_kind_from_def_id(trait_ref.def_id)?;
            let mir_ty::TyKind::Param(param_ty) = trait_ref.self_ty().kind() else {
                return None;
            };
            Some(generics.type_param(*param_ty, tcx).def_id)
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
    /// closure among them, can use its contract as instantiated rather than analyzing the body
    /// again. The generic analysis stands for the instance once the closures obey what it assumed
    /// of their type parameters; those obligations are recorded here. It requires:
    ///
    /// - each type argument that nests an `FnMut` closure (`Map<Range, F>` given to `collect`) to
    ///   nest it in ADTs only, at a parameter the callee does not call as a closure;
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
        for (idx, arg) in generic_args.iter().enumerate() {
            let Some(ty) = arg.as_type() else {
                continue;
            };
            if !has_fn_mut_closure(self.tcx.mk_args(&[arg])) {
                continue;
            }
            if matches!(ty.kind(), mir_ty::TyKind::Closure(..)) {
                continue;
            }
            let param = self.tcx.generics_of(def_id).param_at(idx, self.tcx).def_id;
            if closure_bounded_params(self.tcx, def_id).contains(&param) {
                tracing::info!(
                    ?ty,
                    "FnMut instance analyzed again: closure nested in a type the callee calls"
                );
                return false;
            }
            if !self.nests_fn_mut_closure_only_in_adts(ty) {
                tracing::info!(
                    ?ty,
                    "FnMut instance analyzed again: closure nested in a type other than an ADT"
                );
                return false;
            }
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

    /// Whether the paths from `ty` to the `FnMut` closures in it pass through ADTs only.
    fn nests_fn_mut_closure_only_in_adts(&self, ty: mir_ty::Ty<'tcx>) -> bool {
        if !has_fn_mut_closure(self.tcx.mk_args(&[ty.into()])) {
            return true;
        }
        match ty.kind() {
            mir_ty::TyKind::Closure(..) => true,
            mir_ty::TyKind::Adt(_, args) => args
                .types()
                .all(|ty| self.nests_fn_mut_closure_only_in_adts(ty)),
            _ => false,
        }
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

    /// Fixes the closure type parameters whose final state a body resolves where it drops them:
    /// those of which the written contracts state `post!` of a state held as a value. Taken once,
    /// after every contract has been translated, so the choice does not depend on the order
    /// bodies are analyzed in.
    pub fn record_params_resolved_at_drops(&self) {
        *self.fn_mut_reuse.params_resolved_at_drops.borrow_mut() =
            self.fn_mut_reuse.once_post_params.borrow().clone();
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
}
