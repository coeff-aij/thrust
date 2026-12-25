//! Functions that cast a reference to a `#[repr(transparent)]` wrapper, or back, through a raw
//! pointer.
//!
//! Stable Rust has no other way to see a `&[T]` as a `&Wrapper<T>`, so newtypes of unsized types
//! have a constructor whose whole body is `unsafe { &*(raw as *const [T] as *const Self) }`:
//!
//! ```text
//! _2 = &raw const (*_1);
//! _3 = copy _2 as *const Wrapper<T> (PtrToPtr);
//! _0 = &(*_3);
//! ```
//!
//! [`resolve`] replaces it by the reborrow it amounts to, `_0 = &(*_1)`, which Thrust types by the
//! models. A body that does anything else keeps its raw pointers, which are then refused.
//!
//! That the body is defined and is this reborrow follows from what the Rust reference asks:
//!
//! - It reads and writes nothing, so only the references it makes have to be right. Each is to the
//!   type of the parameter's referent or of the result's. One of these wraps the other: it is
//!   `repr(transparent)`, its other fields are `PhantomData`, and it does not restrict the values
//!   of its field. Both types then have the same layout and the same valid values.
//! - No `&mut` is made from a pointer that may not write. The chain is the whole body and the
//!   result has the parameter's lifetime, so the parameter is not used while the result lives.
//! - What a type promises beyond its valid values rests on the lifetimes in it and on its private
//!   fields. The lifetimes agree, and the function may write `Wrapper { field }`: every field of the
//!   wrapper is accessible to it, and the wrapper is not a `#[non_exhaustive]` struct of another
//!   crate. A type invariant is part of the function's contract.

use std::ops::Bound;

use rustc_middle::mir::{self, Body, BorrowKind, Local, RawPtrKind, Rvalue, StatementKind};
use rustc_middle::ty::{self as mir_ty, TyCtxt};
use rustc_span::def_id::DefId;

use crate::analyze;
use crate::refine::TypeBuilder;

/// Replaces `body`, the MIR of `def_id` at `generic_args`, when it is such a cast.
pub fn resolve<'tcx>(
    tcx: TyCtxt<'tcx>,
    type_builder: &TypeBuilder<'tcx>,
    def_id: DefId,
    generic_args: mir_ty::GenericArgsRef<'tcx>,
    body: &mut Body<'tcx>,
) {
    let Some(source) = returned_parameter(body) else {
        return;
    };
    // The optimizations of `THRUST_OPTIMIZED_MIR` remove references the body makes without looking
    // at whether they are valid.
    if tcx.is_closure_like(def_id) || tcx.sess.mir_opt_level() > 1 {
        return;
    }
    // A cast of raw pointers may change any lifetime. `body` and `generic_args` have them erased, so
    // the types are compared as the signature writes them.
    let sig = tcx.liberate_late_bound_regions(def_id, tcx.fn_sig(def_id).instantiate_identity());
    let (
        Some(&mir_ty::TyKind::Ref(source_region, source_ty, _)),
        &mir_ty::TyKind::Ref(result_region, result_ty, mutbl),
    ) = (
        sig.inputs().get(source.as_usize() - 1).map(|ty| ty.kind()),
        sig.output().kind(),
    )
    else {
        return;
    };
    let model_field = |wrapper| {
        let instance = mir_ty::EarlyBinder::bind(wrapper).instantiate(tcx, generic_args);
        type_builder.transparent_field(tcx.erase_regions(instance))
    };
    let wraps = |wrapper, content| is_wrapper_of(tcx, def_id, &model_field, wrapper, content);
    if source_region != result_region
        || !(wraps(result_ty, source_ty) || wraps(source_ty, result_ty))
    {
        return;
    }

    let kind = match mutbl {
        mir_ty::Mutability::Not => BorrowKind::Shared,
        mir_ty::Mutability::Mut => BorrowKind::Mut {
            kind: mir::MutBorrowKind::Default,
        },
    };
    let referent = tcx.mk_place_deref(source.into());
    let mut reborrow = Some(Rvalue::Ref(tcx.lifetimes.re_erased, kind, referent));
    let block = &mut body.basic_blocks.as_mut()[mir::START_BLOCK];
    for statement in block.statements.iter_mut().rev() {
        let StatementKind::Assign(assign) = &mut statement.kind else {
            continue;
        };
        match reborrow.take() {
            Some(reborrow) => assign.1 = reborrow,
            None => statement.make_nop(),
        }
    }
}

/// The parameter whose referent `body` returns a reference to, when its assignments are a chain
/// of reborrows and casts of the parameter, each of the one before, that makes a `&mut` only from
/// what may write, and references only to the type of the parameter's referent or the result's.
fn returned_parameter(body: &Body<'_>) -> Option<Local> {
    let [block] = &body.basic_blocks.raw else {
        return None;
    };
    let ty = |local: Local| body.local_decls[local].ty;
    let mut writable = true;
    let mut chain: Option<(Local, Local)> = None;
    for statement in &block.statements {
        let (target, rvalue) = match &statement.kind {
            StatementKind::Assign(assign) => (assign.0.as_local()?, &assign.1),
            StatementKind::StorageLive(_) | StatementKind::StorageDead(_) | StatementKind::Nop => {
                continue
            }
            _ => return None,
        };
        let operand = match rvalue {
            Rvalue::Use(operand) | Rvalue::Cast(mir::CastKind::PtrToPtr, operand, _) => {
                operand.place()?.as_local()?
            }
            Rvalue::Ref(_, _, place) | Rvalue::RawPtr(_, place) => dereferenced_local(place)?,
            _ => return None,
        };
        let (source, last) = chain.unwrap_or((operand, operand));
        if operand != last {
            return None;
        }
        writable &= ty(operand).ref_mutability() != Some(mir_ty::Mutability::Not);
        if let Rvalue::RawPtr(kind, _) = rvalue {
            writable &= *kind == RawPtrKind::Mut;
        }
        if let Some(mutability) = ty(target).ref_mutability() {
            let ends = [source, mir::RETURN_PLACE].map(|end| ty(end).builtin_deref(false));
            if mutability.is_mut() && !writable || !ends.contains(&ty(target).builtin_deref(false))
            {
                return None;
            }
        }
        chain = Some((source, target));
    }
    let (source, last) = chain?;
    let is_parameter = body.args_iter().any(|parameter| parameter == source);
    (is_parameter && last == mir::RETURN_PLACE).then_some(source)
}

/// The local `p` of the place `*p`.
fn dereferenced_local(place: &mir::Place<'_>) -> Option<Local> {
    (place.projection.as_slice() == [mir::PlaceElem::Deref]).then_some(place.local)
}

/// Whether every `content` in memory is a `wrapper` with the same value in the logic, and
/// `function` may access the fields between them. `model_field` gives the field of a struct whose
/// value is the struct's.
fn is_wrapper_of<'tcx>(
    tcx: TyCtxt<'tcx>,
    function: DefId,
    model_field: &impl Fn(mir_ty::Ty<'tcx>) -> Option<usize>,
    wrapper: mir_ty::Ty<'tcx>,
    content: mir_ty::Ty<'tcx>,
) -> bool {
    let mir_ty::TyKind::Adt(adt, args) = wrapper.kind() else {
        return false;
    };
    // Not every value of the field is one of a struct with a restricted range.
    let any_value = (Bound::Unbounded, Bound::Unbounded);
    if !adt.repr().transparent() || tcx.layout_scalar_valid_range(adt.did()) != any_value {
        return false;
    }
    let Some(wrapped) = model_field(wrapper) else {
        return false;
    };
    // `Wrapper { field }` is an error in another crate, whatever the fields' visibility.
    let variant = adt.non_enum_variant();
    if variant.field_list_has_applicable_non_exhaustive() {
        return false;
    }
    // `repr(transparent)` allows more fields: the one the struct has the layout of, where the model
    // is that of a `Ghost`, and zero-sized ones, which may be of a type without values.
    let mut fields = variant.fields.iter().enumerate();
    fields.all(|(idx, field)| {
        let ty = field.ty(tcx, args);
        let expected = if idx == wrapped {
            ty == content || is_wrapper_of(tcx, function, model_field, ty, content)
        } else {
            analyze::derive::is_phantom_data(tcx, ty)
        };
        expected && field.vis.is_accessible_from(function, tcx)
    })
}
