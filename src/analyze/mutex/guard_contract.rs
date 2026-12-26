//! The invariant of a guard that a written contract does not show.
//!
//! A contract over a type parameter `T` says nothing of the guard in a `T` at
//! `T = MutexGuard<'_, i64>`, and neither does one over `K::G`. There the contract has the
//! invariant of the guard's mutex: it requires it of every guard it is given, owned or behind a
//! `&mut`, and ensures it of every guard it leaves behind a `&mut` or returns. It is a conjunct of
//! the function's type, as a type invariant is (`local_def::Analyzer::conjoin_type_invariants`), so
//! a call, a function value and a `pre!` all have it, and the body analyzed at the instance is
//! checked against it.
//!
//! Where the signature shows the guard, the contract is taken as it is written, and an inferred
//! contract needs no conjunct, since its unknowns range over the guard. A function that Thrust does
//! not analyze requires the invariant of every guard it is given, shown or not: nothing checks that
//! its contract asks for what its body releases.

use rustc_middle::ty as mir_ty;
use rustc_span::def_id::DefId;

use super::held_guard::{GuardPlaces, HeldGuard};
use super::{stop_at_unfollowed_guard, GuardTypes};
use crate::analyze::{self, Analyzer, Reach};
use crate::chc;
use crate::refine::TypeBuilder;
use crate::rty;

/// A parameter or the result of a signature.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SignaturePosition {
    Param(usize),
    Result,
}

/// The function whose signature a contract is written for, at the generic arguments it is used
/// with: for a method of an impl, the trait's method, which its callers may know it by.
#[derive(Debug, Clone, Copy)]
pub struct ContractSignature<'tcx> {
    pub def_id: DefId,
    pub generic_args: mir_ty::GenericArgsRef<'tcx>,
}

type ContractRefinement = rty::Refinement<rty::FunctionParamIdx>;

impl<'tcx> GuardTypes<'tcx> {
    /// Whether a function from `inputs` to `output` may give its caller a `&mut` to a guard's
    /// owner, through which the guard changes after the function has returned.
    pub(super) fn may_give_loan(
        &self,
        inputs: &[mir_ty::Ty<'tcx>],
        output: mir_ty::Ty<'tcx>,
    ) -> bool {
        self.lends_guard(output) || inputs.iter().any(|ty| self.may_be_given_loan(*ty))
    }
}

impl<'tcx> Analyzer<'tcx> {
    /// Whether `contract`, used in `owner`, has a guard at `position` that its signature does not
    /// show: one in what a type parameter or an associated type stands for there.
    pub fn hides_guard(
        &self,
        contract: ContractSignature<'tcx>,
        owner: DefId,
        position: SignaturePosition,
    ) -> bool {
        let tcx = self.tcx;
        let at_use = mir_ty::TypingEnv::post_analysis(tcx, owner);
        let Some(guard_types) = self.guard_types(at_use) else {
            return false;
        };
        let sig = tcx.fn_sig(contract.def_id).instantiate_identity();
        let sig = tcx.instantiate_bound_regions_with_erased(sig);
        let written = match position {
            SignaturePosition::Param(idx) => sig.inputs().get(idx).copied(),
            SignaturePosition::Result => Some(sig.output()),
        };
        // A ghost const argument is no parameter of the signature.
        let Some(written) = written else {
            return false;
        };
        let in_signature = mir_ty::TypingEnv::post_analysis(tcx, contract.def_id);
        let written = analyze::normalize(tcx, in_signature, written);
        analyze::reaches(tcx, in_signature, written, |ty| match ty.kind() {
            mir_ty::TyKind::Param(_) | mir_ty::TyKind::Alias(..) => {
                let ty = mir_ty::EarlyBinder::bind(ty).instantiate(tcx, contract.generic_args);
                let ty = analyze::normalize(tcx, at_use, ty);
                if guard_types.has_guard(ty) {
                    Reach::Found
                } else {
                    Reach::Stop
                }
            }
            mir_ty::TyKind::Ref(_, _, mir_ty::Mutability::Not) | mir_ty::TyKind::RawPtr(..) => {
                Reach::Stop
            }
            _ => Reach::Parts,
        })
    }

    /// The invariants of the guards that a function of the parameter types `inputs` is given at the
    /// positions `covers` holds of, owned or behind a `&mut`, as refinements of its last parameter.
    pub fn guards_kept_at_entry(
        &self,
        type_builder: &TypeBuilder<'tcx>,
        inputs: &[mir_ty::Ty<'tcx>],
        covers: impl Fn(SignaturePosition) -> bool,
    ) -> Vec<ContractRefinement> {
        let mut kept = Vec::new();
        for (idx, ty) in inputs.iter().enumerate() {
            if !covers(SignaturePosition::Param(idx)) {
                continue;
            }
            let value = if idx == inputs.len() - 1 {
                chc::Term::var(rty::RefinedTypeVar::Value)
            } else {
                chc::Term::var(rty::RefinedTypeVar::Free(idx.into()))
            };
            kept.extend(self.invariants_of_held(
                type_builder,
                *ty,
                value,
                GuardPlaces::OwnedAndLent,
            ));
        }
        kept
    }

    /// The invariants of the guards that a function from `inputs` to `output` returns or leaves
    /// behind a `&mut` at the positions `covers` holds of, as refinements of its result. None if it
    /// may give a `&mut` to a guard back: the guard behind it changes later.
    pub fn guards_kept_at_exit(
        &self,
        type_builder: &TypeBuilder<'tcx>,
        inputs: &[mir_ty::Ty<'tcx>],
        output: mir_ty::Ty<'tcx>,
        covers: impl Fn(SignaturePosition) -> bool,
    ) -> Vec<ContractRefinement> {
        let typing_env = mir_ty::TypingEnv::post_analysis(self.tcx, type_builder.owner_fn_id());
        let may_give_loan = self
            .guard_types(typing_env)
            .is_none_or(|guard_types| guard_types.may_give_loan(inputs, output));
        if may_give_loan {
            return Vec::new();
        }
        let mut kept = Vec::new();
        for (idx, ty) in inputs.iter().enumerate() {
            if covers(SignaturePosition::Param(idx)) {
                let value = chc::Term::var(rty::RefinedTypeVar::Free(idx.into()));
                kept.extend(self.invariants_of_held(
                    type_builder,
                    *ty,
                    value,
                    GuardPlaces::LentAtEnd,
                ));
            }
        }
        if covers(SignaturePosition::Result) {
            let value = chc::Term::var(rty::RefinedTypeVar::Value);
            kept.extend(self.invariants_of_held(type_builder, output, value, GuardPlaces::Owned));
        }
        kept
    }

    fn invariants_of_held(
        &self,
        type_builder: &TypeBuilder<'tcx>,
        ty: mir_ty::Ty<'tcx>,
        value: chc::Term<rty::RefinedTypeVar<rty::FunctionParamIdx>>,
        places: GuardPlaces,
    ) -> Vec<ContractRefinement> {
        let held = self
            .held_guards(type_builder, ty, value, places)
            .unwrap_or_else(|unfollowed| {
                let span = self.tcx.def_span(type_builder.owner_fn_id());
                stop_at_unfollowed_guard(self.tcx, span, unfollowed)
            });
        held.into_iter()
            .map(|guard| self.contract_refinement(type_builder, guard))
            .collect()
    }

    fn contract_refinement(
        &self,
        type_builder: &TypeBuilder<'tcx>,
        guard: HeldGuard<'tcx, rty::RefinedTypeVar<rty::FunctionParamIdx>>,
    ) -> ContractRefinement {
        match self.guard_invariant(type_builder, &guard) {
            chc::Formula::Atom(invariant) if guard.condition.is_top() => invariant.into(),
            invariant => guard.condition.implies(invariant).into(),
        }
    }

    /// Stops at a use in `owner` of `callee`, which Thrust does not analyze, that takes a guard
    /// from `inputs` and may give a `&mut` to it back, as `Box::leak` does: nothing would release
    /// the guard, nor check what is written through the `&mut`.
    pub fn reject_leaked_guard(
        &self,
        callee: DefId,
        inputs: &[mir_ty::Ty<'tcx>],
        output: mir_ty::Ty<'tcx>,
        owner: DefId,
    ) {
        let tcx = self.tcx;
        let typing_env = mir_ty::TypingEnv::post_analysis(tcx, owner);
        let Some(guard_types) = self.guard_types(typing_env) else {
            return;
        };
        let takes_guard = inputs.iter().any(|ty| guard_types.owns_guard(*ty));
        if takes_guard && guard_types.may_give_loan(inputs, output) {
            tcx.dcx().span_fatal(
                tcx.def_span(owner),
                format!(
                    "`{}` takes a `MutexGuard` and may give back a `&mut` to one: what is written \
                     through it would not be checked against the mutex's invariant",
                    tcx.def_path_str(callee)
                ),
            );
        }
    }
}
