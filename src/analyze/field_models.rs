//! Refuses the use of a field of a struct or an enum whose written `Model` does not have every value
//! of the field.
//!
//! A field is read out of the value that the logic has of the struct, at the type that the `Model`
//! gives this value. That type may state facts that values of the field lack: with the model of a
//! `u64` for a struct of an `i64`, code that holds a `&mut` to the field may write a negative number,
//! and the struct's value is then assumed not to be negative.

use rustc_abi::FIRST_VARIANT;
use rustc_middle::mir::visit::{MutatingUseContext, PlaceContext, Visitor};
use rustc_middle::mir::{Body, Location, Place, PlaceElem};
use rustc_middle::ty::TyCtxt;

use crate::refine::TypeBuilder;

/// Stops at the first use in `body` of a field that its type's `Model` does not have every value of.
pub fn check<'tcx>(tcx: TyCtxt<'tcx>, type_builder: &TypeBuilder<'tcx>, body: &Body<'tcx>) {
    let mut fields = FieldUses {
        tcx,
        type_builder,
        body,
    };
    fields.visit_body(body);
}

struct FieldUses<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    type_builder: &'a TypeBuilder<'tcx>,
    body: &'a Body<'tcx>,
}

impl<'tcx> Visitor<'tcx> for FieldUses<'_, 'tcx> {
    fn visit_place(&mut self, place: &Place<'tcx>, context: PlaceContext, location: Location) {
        // A drop reads nothing.
        if !context.is_use() || context == PlaceContext::MutatingUse(MutatingUseContext::Drop) {
            return;
        }
        for (base, elem) in place.iter_projections() {
            let PlaceElem::Field(idx, field_ty) = elem else {
                continue;
            };
            let base = base.ty(self.body, self.tcx);
            let Some(adt) = base.ty.ty_adt_def().filter(|adt| !adt.is_union()) else {
                continue;
            };
            if self.type_builder.models_field(base.ty, idx, field_ty) {
                continue;
            }
            let variant = adt.variant(base.variant_index.unwrap_or(FIRST_VARIANT));
            self.tcx.dcx().span_fatal(
                self.body.source_info(location).span,
                format!(
                    "thrust: the field `{}` of `{}` is used, but the `Model` of `{}` does not have \
                     every value of `{field_ty}` in its place, which is not supported; give it the \
                     model of `{field_ty}` there, and state the range in a type invariant or a \
                     contract",
                    variant.fields[idx].name, variant.name, base.ty,
                ),
            );
        }
    }
}
