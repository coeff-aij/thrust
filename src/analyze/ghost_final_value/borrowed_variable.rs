//! Refuses a `ghost!` or a `choose!` that names a variable while it is mutably borrowed.
//!
//! The logic gives a borrowed variable the final value of the borrow from the start. rustc reports
//! a read of such a variable, but a formula names its variables without a use in the MIR, so its
//! borrow check sees none of these reads. Here each is checked against the loans in scope at the
//! `ghost!`, as the borrow check does for the reads of the program.
//!
//! A read that the macro puts in the program instead would refuse more: a ghost may name a
//! variable that was moved, for the value it had, and in a closure the read would capture it.
//!
//! The ghosts of a `for` loop are left out: their markers take a reference to what they read, which
//! the borrow check sees.

use rustc_borrowck::consumers::{
    get_bodies_with_borrowck_facts, places_conflict, BodyWithBorrowckFacts, BorrowData, Borrows,
    ConsumerOptions, PlaceConflictBias, TwoPhaseActivation,
};
use rustc_middle::mir::{self, Location};
use rustc_middle::ty::{self as mir_ty, TyCtxt};
use rustc_mir_dataflow::Analysis as _;
use rustc_span::def_id::{DefId, LocalDefId};

use crate::analyze::annot;
use crate::analyze::basic_block::{places_named, FormulaMarker};

/// Checks the bodies of the function `root` and its closures, before the borrow check of `root`
/// lets them be changed.
pub fn check(tcx: TyCtxt<'_>, root: LocalDefId) {
    if tcx.is_typeck_child(root.to_def_id()) {
        return;
    }
    let bodies = || std::iter::once(root).chain(tcx.nested_bodies_within(root));
    if bodies().all(|def_id| ghosts(tcx, &tcx.mir_promoted(def_id).0.borrow()).is_empty()) {
        return;
    }
    let checked =
        get_bodies_with_borrowck_facts(tcx, root, ConsumerOptions::RegionInferenceContext);
    for def_id in bodies() {
        check_body(tcx, &checked[&def_id]);
    }
}

/// The calls of `body` that stand for a `ghost!` or a `choose!`, with its formula function.
fn ghosts<'tcx>(tcx: TyCtxt<'tcx>, body: &mir::Body<'tcx>) -> Vec<(Location, &'static str, DefId)> {
    let markers = [
        ("ghost!", annot::ghost_marker_path()),
        ("choose!", annot::choose_marker_path()),
    ];
    let ghost_called = |terminator: &mir::Terminator<'tcx>| {
        let mir::TerminatorKind::Call { func, .. } = &terminator.kind else {
            return None;
        };
        let (callee, args) = func.const_fn_def()?;
        let (what, _) = markers
            .iter()
            .find(|(_, path)| annot::has_thrust_attr(tcx, callee, path))?;
        match *args.type_at(0).kind() {
            mir_ty::TyKind::FnDef(formula_fn, _) => Some((*what, formula_fn)),
            // The formula has a type error, which rustc has reported.
            _ => None,
        }
    };
    body.basic_blocks
        .iter_enumerated()
        .filter_map(|(block, data)| {
            let (what, formula_fn) = ghost_called(data.terminator())?;
            Some((body.terminator_loc(block), what, formula_fn))
        })
        .collect()
}

fn check_body<'tcx>(tcx: TyCtxt<'tcx>, checked: &BodyWithBorrowckFacts<'tcx>) {
    let body = &checked.body;
    let loans = &checked.borrow_set;
    let mut in_scope = Borrows::new(tcx, body, &checked.region_inference_context, loans)
        .iterate_to_fixpoint(tcx, body, None)
        .into_results_cursor(body);
    for (location, what, formula_fn) in ghosts(tcx, body) {
        in_scope.seek_before_primary_effect(location);
        let source_info = body.source_info(location);
        let first_named = FormulaMarker::Ghost.first_named_param();
        for (name, read) in places_named(tcx, body, formula_fn, first_named, source_info.scope) {
            let borrowed = in_scope.get().iter().map(|loan| &loans[loan]).find(|loan| {
                is_mutable_at(body, loan, location)
                    && places_conflict(
                        tcx,
                        body,
                        loan.borrowed_place(),
                        read,
                        PlaceConflictBias::Overlap,
                    )
            });
            let Some(loan) = borrowed else {
                continue;
            };
            tcx.dcx()
                .struct_span_err(
                    name.span,
                    format!(
                        "this `{what}` reads `{name}` while it is mutably borrowed: its value is \
                         then the final value of the borrow"
                    ),
                )
                .with_span_note(
                    body.source_info(loan.reserve_location()).span,
                    "it is borrowed here, and the borrow is used later",
                )
                .with_help(format!(
                    "take the ghost before the borrow or after its last use; while a borrow `r` of \
                     `{name}` lasts, `*r` is the current value. If only another part of `{name}` \
                     is borrowed, take a `&` to the part to read, and read that in the ghost"
                ))
                .emit();
        }
    }
}

/// Whether `loan`, in scope at `location`, is a mutable one there: a two-phase borrow is a shared
/// one from its reservation to its activation (`rustc_borrowck::path_utils::is_active`).
fn is_mutable_at(body: &mir::Body<'_>, loan: &BorrowData<'_>, location: Location) -> bool {
    let dominators = body.basic_blocks.dominators();
    let is_active = match loan.activation_location() {
        TwoPhaseActivation::NotTwoPhase => true,
        TwoPhaseActivation::NotActivated => false,
        TwoPhaseActivation::ActivatedAt(activation) => {
            let reserved = loan.reserve_location().successor_within_block();
            activation.dominates(location, dominators) || !reserved.dominates(location, dominators)
        }
    };
    is_active && matches!(loan.kind(), mir::BorrowKind::Mut { .. })
}
