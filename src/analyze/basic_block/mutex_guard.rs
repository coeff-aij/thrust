//! The obligation of a `MutexGuard`: where it is released, what it guards satisfies the invariant
//! of its mutex ([`analyze::mutex`]).

use rustc_middle::mir::{self, Operand};
use rustc_middle::ty as mir_ty;
use rustc_span::def_id::DefId;

use super::Analyzer;
use crate::analyze;
use crate::analyze::mutex::GuardPlaces;
use crate::chc;
use crate::refine::Var;
use crate::rty::{self, Subtyping as _};

impl<'tcx> Analyzer<'tcx, '_> {
    /// Requires the invariant of the mutex of each guard that dropping `place` releases.
    pub(super) fn release_guards(&mut self, place: mir::Place<'tcx>) {
        let ty = place.ty(&self.local_decls, self.tcx).ty;
        // Live only for a drop that its drop flag skips, as in `drop_local`.
        if self.owns_guard(ty) && self.env.contains_local(place.local) {
            let value = self.place_type(&place).into();
            self.require_lock_invariants(ty, value);
        }
    }

    /// Requires the invariant of the mutex of each guard that `value` owns, where it goes without
    /// a drop: `mem::forget` releases no lock, but ends the borrow of the mutex, after which
    /// `into_inner` gives what the guard left there.
    pub(super) fn require_lock_invariants_of_operand(&mut self, value: Operand<'tcx>) {
        let ty = value.ty(&self.local_decls, self.tcx);
        if self.owns_guard(ty) {
            let value = self.operand_refined_type(value);
            self.require_lock_invariants(ty, value);
        }
    }

    /// The guards of a closure called by value (`FnOnce::call_once` of `def_id` at `args`) whose
    /// body only borrows the closure: they are released after the body, where no MIR drops them. A
    /// body that has the closure by `&` leaves what they guard as it is, and so they keep the
    /// invariant if they have it at the call.
    pub(super) fn release_called_closure(
        &mut self,
        def_id: DefId,
        args: mir_ty::GenericArgsRef<'tcx>,
        operands: &[Operand<'tcx>],
    ) {
        let trait_did = self.tcx.trait_of_assoc(def_id);
        if trait_did.is_none() || trait_did != self.tcx.lang_items().fn_once_trait() {
            return;
        }
        let closure = args.type_at(0);
        match analyze::mutex::called_closure_kind(closure) {
            Some(mir_ty::ClosureKind::Fn) => {
                self.require_lock_invariants_of_operand(operands[0].clone())
            }
            Some(mir_ty::ClosureKind::FnMut) if self.owns_guard(closure) => {
                self.tcx.dcx().span_fatal(
                    self.terminator_span(),
                    "this call by value releases the `MutexGuard` the closure owns after the \
                     closure ran, without a check of what the mutex then holds",
                );
            }
            _ => {}
        }
    }

    /// Stops at a cast of the pointer `source_ty` to one to the trait object `dyn_ty` that hides a
    /// guard: a method called through the trait object may change what it guards, and the drop
    /// releases it, where neither the contract of the trait nor the caller shows it.
    pub(super) fn reject_hidden_guard(
        &self,
        source_ty: mir_ty::Ty<'tcx>,
        dyn_ty: mir_ty::Ty<'tcx>,
    ) {
        let hides_guard = self
            .ctx
            .guard_types(self.typing_env)
            .is_some_and(|guard_types| guard_types.has_guard(source_ty));
        if hides_guard {
            self.tcx.dcx().span_fatal(
                self.terminator_span(),
                format!(
                    "`{source_ty}` has a `MutexGuard` and is made a `{dyn_ty}`, which would change \
                     or release it without a check of what the mutex then holds"
                ),
            );
        }
    }

    /// Stops at a constant or a static that holds a mutex: each use of a constant makes a mutex of
    /// its own, which no call of `Mutex::new` in a body numbers, and no body makes a static.
    pub(super) fn reject_mutex_in_constant(&self, ty: mir_ty::Ty<'tcx>) {
        let is_mutex = self
            .ctx
            .lock_defs()
            .is_some_and(|locks| locks.locked_payload(ty).is_some());
        if is_mutex {
            self.tcx.dcx().span_fatal(
                self.tcx.def_span(self.type_builder.owner_fn_id()),
                format!(
                    "a `{ty}` in a constant or a static is not supported: make the mutex with \
                     `Mutex::new` in a function and share it by `&` or `Arc`"
                ),
            );
        }
    }

    fn owns_guard(&self, ty: mir_ty::Ty<'tcx>) -> bool {
        self.ctx
            .guard_types(self.typing_env)
            .is_some_and(|guard_types| guard_types.owns_guard(ty))
    }

    fn terminator_span(&self) -> rustc_span::Span {
        self.body.basic_blocks[self.basic_block]
            .terminator()
            .source_info
            .span
    }

    /// Requires the invariant of the mutex of each guard that a value of type `ty`, typed `value`,
    /// owns.
    fn require_lock_invariants(&mut self, ty: mir_ty::Ty<'tcx>, value: rty::RefinedType<Var>) {
        let owner = chc::Term::var(rty::RefinedTypeVar::Value);
        let guards = self
            .ctx
            .held_guards(&self.type_builder, ty, owner, GuardPlaces::Owned)
            .unwrap_or_else(|unfollowed| {
                analyze::mutex::stop_at_unfollowed_guard(
                    self.tcx,
                    self.terminator_span(),
                    unfollowed,
                )
            });
        let ty = value.clone().strip_refinement().vacuous();
        for guard in guards {
            let invariant = self.ctx.guard_invariant(&self.type_builder, &guard);
            let mut given = value.clone();
            if !guard.condition.is_top() {
                given.extend_refinement(guard.condition.into());
            }
            let expected = rty::RefinedType::new(ty.clone(), invariant.into());
            let clauses = self.env.relate_sub_refined_type(&given, &expected);
            self.ctx.extend_clauses(clauses);
        }
    }
}
