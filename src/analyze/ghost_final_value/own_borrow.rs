//! Refuses a ghost that may keep a value whose type holds itself through a `&mut`, such as
//! `enum L { Nil, Cons(Mut<L>) }`: `*r = ghost!(L::Cons(r))` would make `!r` a value with `!r`
//! inside.
//!
//! The type of what a ghost keeps decides, not the type of the place it is stored in: a `Ghost<L>`
//! is an `L` in the logic, and a function generic over the content borrows a place that holds such
//! a ghost without naming `L`. A ghost of a type parameter is checked where a body names the
//! ghost's type at an instance, and where an impl gives the function that makes the value.
//!
//! One type escapes: in a function generic over `T`, a ghost of `enum N<T: Tr> { Nil,
//! Cons(Mut<T::A>) }` where the caller has `T::A = N<T>`. Nothing is proved with it, as Thrust does
//! not support an enum with a field of an associated type; the check has to follow the instances
//! once it does (`tests/ui/fail/ghost_final_value/kept_at_caller.rs`).

use std::collections::HashSet;

use rustc_middle::mir;
use rustc_span::Span;

use super::SpecFnInstance;
use crate::analyze;
use crate::refine::TypeBuilder;

const MAY_KEEP_OWN_BORROW: &str =
    "may keep a value whose type holds itself through a `&mut`: stored through a borrow that it \
     keeps, it would make the final value a part of itself. Keep what the specification needs of \
     such a value instead, such as a `Seq` of its elements";

impl<'tcx> analyze::Analyzer<'tcx> {
    /// Stops if a ghost in one of `locals` may keep such a value.
    pub fn reject_ghost_of_own_borrow<'a>(
        &self,
        locals: impl IntoIterator<Item = &'a mir::LocalDecl<'tcx>>,
        type_builder: &TypeBuilder<'tcx>,
    ) where
        'tcx: 'a,
    {
        let mut checked = HashSet::new();
        for decl in locals {
            if checked.insert(decl.ty) && type_builder.may_hold_ghost_of_own_borrow(decl.ty) {
                self.tcx.dcx().span_fatal(
                    decl.source_info.span,
                    format!(
                        "a ghost in a value of type `{}` {MAY_KEEP_OWN_BORROW}",
                        decl.ty
                    ),
                );
            }
        }
    }

    /// Stops if `item`, the item of an impl that a call in the term of a ghost, at `call`, may
    /// stand for at a type parameter, takes or returns such a value.
    pub(super) fn reject_own_borrow_in_signature(&self, item: &SpecFnInstance<'tcx>, call: Span) {
        let type_builder = self.type_builder(self.def_ids(), item.owner);
        let mut tys = self.signature_tys(item).iter();
        let Some(ty) = tys.find(|ty| type_builder.may_hold_own_borrow(*ty)) else {
            return;
        };
        self.tcx
            .dcx()
            .struct_span_fatal(
                call,
                format!("this call in a ghost value {MAY_KEEP_OWN_BORROW}"),
            )
            .with_span_note(
                self.tcx.def_span(item.def_id),
                format!("at a type parameter the call may stand for this, over the type `{ty}`"),
            )
            .emit()
    }
}
