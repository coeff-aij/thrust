//! The check that a body hands on a value that is not `Copy` by a `move` only, never by a `copy`.
//!
//! The analysis relies on it. A `&mut` is a pair of its current and final values, and handing it on
//! reborrows it (`ReborrowVisitor`), which orders the writes rightly only while the source is not
//! used again; and a value that holds a `&mut` resolves it where the value dies, except for the
//! parts moved out of it (`drop_point`). The borrow checker's MIR has this form, but an
//! optimization may replace a move by a copy of another place that still holds the value, and then
//! use both places.

use rustc_middle::mir::visit::{NonMutatingUseContext, PlaceContext, Visitor};
use rustc_middle::mir::{Body, Location, Place, Rvalue};
use rustc_middle::ty::{TyCtxt, TypingEnv};

/// Stops at a `copy` of a value that is not `Copy`.
pub fn check<'tcx>(tcx: TyCtxt<'tcx>, typing_env: TypingEnv<'tcx>, body: &Body<'tcx>) {
    if let Some((place, location)) = first_copy(tcx, typing_env, body) {
        let ty = place.ty(&body.local_decls, tcx).ty;
        tcx.dcx().span_fatal(
            body.source_info(location).span,
            format!(
                "unsupported MIR: `{place:?}` is copied, but its type `{ty}` is not `Copy`; a MIR \
                 optimization replaced a move by this copy"
            ),
        );
    }
}

fn first_copy<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &Body<'tcx>,
) -> Option<(Place<'tcx>, Location)> {
    let mut finder = CopyFinder {
        tcx,
        typing_env,
        body,
        found: None,
    };
    finder.visit_body(body);
    finder.found
}

struct CopyFinder<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &'a Body<'tcx>,
    found: Option<(Place<'tcx>, Location)>,
}

impl<'tcx> CopyFinder<'_, 'tcx> {
    fn visit_copied(&mut self, place: Place<'tcx>, location: Location) {
        let ty = place.ty(&self.body.local_decls, self.tcx).ty;
        if !self.tcx.type_is_copy_modulo_regions(self.typing_env, ty) {
            self.found.get_or_insert((place, location));
        }
    }
}

impl<'tcx> Visitor<'tcx> for CopyFinder<'_, 'tcx> {
    fn visit_rvalue(&mut self, rvalue: &Rvalue<'tcx>, location: Location) {
        if let Rvalue::CopyForDeref(place) = rvalue {
            self.visit_copied(*place, location);
        }
        self.super_rvalue(rvalue, location);
    }

    fn visit_place(&mut self, place: &Place<'tcx>, context: PlaceContext, location: Location) {
        if context == PlaceContext::NonMutatingUse(NonMutatingUseContext::Copy) {
            self.visit_copied(*place, location);
        }
        self.super_place(place, context, location);
    }
}

#[cfg(test)]
mod tests;
