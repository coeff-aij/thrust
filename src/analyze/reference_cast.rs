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

use std::ops::Bound;

use rustc_abi::FieldIdx;
use rustc_middle::mir::{self, Body, BorrowKind, Local, RawPtrKind, Rvalue, StatementKind};
use rustc_middle::ty::{self as mir_ty, TyCtxt};
use rustc_span::def_id::DefId;

use crate::refine::TypeBuilder;

/// Replaces `body`, the MIR of `def_id` at `generic_args`, when it is such a cast.
pub fn resolve<'tcx>(
    tcx: TyCtxt<'tcx>,
    type_builder: &TypeBuilder<'tcx>,
    def_id: DefId,
    generic_args: mir_ty::GenericArgsRef<'tcx>,
    body: &mut Body<'tcx>,
) {
    let Some((source, writable)) = returned_parameter(body) else {
        return;
    };
    if tcx.is_closure_like(def_id) {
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
    let typing_env = mir_ty::TypingEnv::post_analysis(tcx, def_id);
    let wraps = |wrapper, content| is_wrapper_of(tcx, typing_env, &model_field, wrapper, content);
    if source_region != result_region
        || (mutbl.is_mut() && !writable)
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
/// of reborrows and casts of the parameter, each of the one before, and whether each of them
/// lets the next one write.
fn returned_parameter(body: &Body<'_>) -> Option<(Local, bool)> {
    let [block] = &body.basic_blocks.raw else {
        return None;
    };
    let mut writable = true;
    let mut chain: Option<(Local, Local)> = None;
    for statement in &block.statements {
        let (target, rvalue) = match &statement.kind {
            StatementKind::Assign(assign) => &**assign,
            StatementKind::StorageLive(_) | StatementKind::StorageDead(_) | StatementKind::Nop => {
                continue
            }
            _ => return None,
        };
        let operand = match rvalue {
            Rvalue::Use(operand) | Rvalue::Cast(mir::CastKind::PtrToPtr, operand, _) => {
                operand.place()?.as_local()?
            }
            Rvalue::Ref(_, kind, place) => {
                writable &= matches!(kind, BorrowKind::Mut { .. });
                dereferenced_local(place)?
            }
            Rvalue::RawPtr(kind, place) => {
                writable &= *kind == RawPtrKind::Mut;
                dereferenced_local(place)?
            }
            _ => return None,
        };
        let source = match chain {
            Some((source, last)) if last == operand => source,
            None if (1..=body.arg_count).contains(&operand.as_usize()) => operand,
            _ => return None,
        };
        chain = Some((source, target.as_local()?));
    }
    chain.and_then(|(source, last)| (last == mir::RETURN_PLACE).then_some((source, writable)))
}

/// The local `p` of the place `*p`.
fn dereferenced_local(place: &mir::Place<'_>) -> Option<Local> {
    (place.projection.as_slice() == [mir::PlaceElem::Deref]).then_some(place.local)
}

/// Whether a `content` in memory is a valid `wrapper` with the same value in the logic, where
/// `model_field` gives the field of a struct whose value is the struct's.
fn is_wrapper_of<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: mir_ty::TypingEnv<'tcx>,
    model_field: &impl Fn(mir_ty::Ty<'tcx>) -> Option<usize>,
    wrapper: mir_ty::Ty<'tcx>,
    content: mir_ty::Ty<'tcx>,
) -> bool {
    let mir_ty::TyKind::Adt(adt, args) = wrapper.kind() else {
        return false;
    };
    // Not every value of the field is one of a struct with a restricted range, as `NonZero`'s.
    let any_value = (Bound::Unbounded, Bound::Unbounded);
    if !adt.repr().transparent() || tcx.layout_scalar_valid_range(adt.did()) != any_value {
        return false;
    }
    let Some(idx) = model_field(wrapper) else {
        return false;
    };
    let field = adt.non_enum_variant().fields[FieldIdx::from_usize(idx)].ty(tcx, args);
    // rustc checks that a `repr(transparent)` struct has at most one field that is not a
    // zero-sized type of alignment 1, whose layout it has. The model may be another field's, a
    // `Ghost`'s.
    let is_1zst = tcx
        .layout_of(typing_env.as_query_input(tcx.erase_regions(field)))
        .is_ok_and(|layout| layout.is_1zst());
    !is_1zst && (field == content || is_wrapper_of(tcx, typing_env, model_field, field, content))
}
