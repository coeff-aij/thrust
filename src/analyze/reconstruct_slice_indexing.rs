//! Reconstructs slice indexing calls erased by MIR lowering.

use rustc_hir::def::Namespace;
use rustc_hir::lang_items::LangItem;
use rustc_middle::mir::{
    self, BasicBlock, Body, Local, Operand, Rvalue, StatementKind, TerminatorKind,
};
use rustc_middle::ty::{self as mir_ty, Ty, TyCtxt};
use rustc_span::def_id::DefId;
use rustc_span::source_map::Spanned;
use rustc_span::{sym, Symbol};

use crate::analyze;

/// The bounds-check block emitted for an indexing expression.
struct BoundsCheck<'tcx> {
    block: BasicBlock,
    condition_local: Option<Local>,
    len: Operand<'tcx>,
    index_local: Local,
    target: BasicBlock,
    unwind: mir::UnwindAction,
    source_info: mir::SourceInfo,
}

/// An access of an element of a slice or an array.
struct SliceAccess<'tcx> {
    indexed_place: mir::Place<'tcx>,
    index: Local,
    /// The reference to the slice, or the array place that is borrowed and unsized to one.
    receiver: mir::Place<'tcx>,
    receiver_is_array: bool,
    receiver_mutability: mir_ty::Mutability,
    slice_ty: Ty<'tcx>,
    elem_ty: Ty<'tcx>,
    mutable: bool,
}

/// Where a call of `index` is put: at the end of `block`, returning to `target`.
struct CallSite {
    block: BasicBlock,
    target: BasicBlock,
    unwind: mir::UnwindAction,
    source_info: mir::SourceInfo,
}

/// A use of an element of a slice or an array.
struct ElementUse<'tcx> {
    /// The place up to its first index: an element that is not reached through another one.
    indexed_place: mir::Place<'tcx>,
    location: mir::Location,
    is_mutating: bool,
}

/// Collects the uses of elements in what it visits.
struct ElementUseFinder<'tcx> {
    tcx: TyCtxt<'tcx>,
    uses: Vec<ElementUse<'tcx>>,
}

impl<'tcx> mir::visit::Visitor<'tcx> for ElementUseFinder<'tcx> {
    fn visit_place(
        &mut self,
        place: &mir::Place<'tcx>,
        context: mir::visit::PlaceContext,
        location: mir::Location,
    ) {
        let is_index = |elem: &mir::PlaceElem<'tcx>| matches!(elem, mir::PlaceElem::Index(_));
        let elems = place.projection.as_slice();
        let Some(first_index) = elems.iter().position(is_index) else {
            return;
        };
        self.uses.push(ElementUse {
            indexed_place: mir::Place {
                local: place.local,
                projection: self.tcx.mk_place_elems(&elems[..=first_index]),
            },
            location,
            is_mutating: context.is_mutating_use(),
        });
    }
}

struct ReadFinder {
    local: Local,
    found: bool,
}

impl<'tcx> mir::visit::Visitor<'tcx> for ReadFinder {
    fn visit_local(&mut self, local: Local, context: mir::visit::PlaceContext, _: mir::Location) {
        let is_store =
            context == mir::visit::PlaceContext::MutatingUse(mir::visit::MutatingUseContext::Store);
        if local == self.local && context.is_use() && !is_store {
            self.found = true;
        }
    }
}

/// Reconstructs the trait call erased by MIR's first-class slice indexing operation.
///
/// For example, optimized MIR for `slice[index]` contains:
///
/// ```text
/// fn shared_slice_index(_1: &[i32], _2: usize) -> i32 {
///     let mut _0: i32;
///     let mut _3: usize;
///     let mut _4: bool;
///
///     bb0: {
///         _3 = PtrMetadata(copy _1);
///         _4 = Lt(copy _2, copy _3);
///         assert(move _4, "index out of bounds: the length is {} but the index is {}", move _3, copy _2) -> [success: bb1, unwind continue];
///     }
///
///     bb1: {
///         _0 = copy (*_1)[_2];
///         return;
///     }
/// }
/// ```
///
/// This reconstruction replaces that sequence with an `Index::index` or `IndexMut::index_mut`
/// call terminator and rewrites the indexed place to dereference its result:
///
/// ```text
/// fn shared_slice_index(_1: &[i32], _2: usize) -> i32 {
///     let mut _0: i32;
///     let _5: &i32;
///
///     bb0: {
///         _5 = <[i32] as Index<usize>>::index(copy _1, copy _2)
///             -> [return: bb1, unwind continue];
///     }
///
///     bb1: {
///         _0 = copy (*_5);
///         return;
///     }
/// }
/// ```
///
/// The analyzer therefore applies the registered trait-method type and remains independent of
/// the model selected for slices.
///
/// The precondition of the call takes the place of the assert's obligation, so a check is replaced
/// only by a call that indexes the sequence whose length the check compares with
/// ([`is_checked_by`]), and keeps its assert otherwise. An access that is left over gets a call of
/// its own ([`call_index_where_used`]).
pub fn reconstruct<'tcx>(tcx: TyCtxt<'tcx>, body: &mut Body<'tcx>) {
    let mut next = 0;
    while next < body.basic_blocks.len() {
        let block = BasicBlock::from_usize(next);
        next += 1;
        let Some(bounds_check) = find_bounds_check(body, block) else {
            continue;
        };
        let region = access_region(body, &bounds_check);
        let Some((access, uses)) = find_slice_access(tcx, body, &bounds_check, &region) else {
            tracing::trace!(?block, "bounds check is not followed by slice indexing");
            read_length_through_reference(tcx, body, &bounds_check);
            continue;
        };
        // The rewritten blocks use a result local defined by this block's new call. Entering the
        // target from another predecessor would leave that local undefined; the region holds
        // only blocks the target dominates.
        assert_eq!(
            body.basic_blocks.predecessors()[bounds_check.target].as_slice(),
            [block],
            "slice indexing target must have exactly one predecessor",
        );

        tracing::debug!(
            assert_block = ?block,
            target = ?bounds_check.target,
            indexed_place = ?access.indexed_place,
            receiver = ?access.receiver,
            mutable = access.mutable,
            "reconstructing a trait method call from slice indexing"
        );
        reconstruct_access(tcx, body, bounds_check, access, &uses);
    }
    call_index_where_used(tcx, body);
}

/// Calls `index` for each access that no bounds check was replaced for, right before the statement
/// or terminator that uses the element. In
///
/// ```text
/// match a[i] { x if { let _ = b[i]; true } => x, _ => 0 }
/// ```
///
/// the arm reads `a[i]` after the check of `b[i]`, whose own element is never read.
fn call_index_where_used<'tcx>(tcx: TyCtxt<'tcx>, body: &mut Body<'tcx>) {
    let mut next = 0;
    while next < body.basic_blocks.len() {
        let block = BasicBlock::from_usize(next);
        next += 1;
        let mut statement_indices = 0..=body.basic_blocks[block].statements.len();
        let first_use = statement_indices.find_map(|statement_index| {
            let location = mir::Location {
                block,
                statement_index,
            };
            Some((location, access_at(tcx, body, location)?))
        });
        let Some((location, access)) = first_use else {
            continue;
        };
        // The rest of the block goes to `target`, which the loop reaches later.
        let source_info = *body.source_info(location);
        let target = split_block(body, location);
        let site = CallSite {
            block,
            target,
            unwind: mir::UnwindAction::Continue,
            source_info,
        };
        let result_local = insert_index_call(tcx, body, &access, &site);
        let use_location = target.start_location();
        replace_place_at(
            body,
            tcx,
            &[use_location],
            access.indexed_place,
            result_local,
        );
    }
}

/// An access of an element that the statement or terminator at `location` uses. An element that is
/// only read comes before one that may be written, whose mutable borrow would hide the value read
/// (`a[i] = a[j]`).
fn access_at<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    location: mir::Location,
) -> Option<SliceAccess<'tcx>> {
    let mut finder = ElementUseFinder {
        tcx,
        uses: Vec::new(),
    };
    analyze::two_phase_borrow::visit_location(body, &mut finder, location);
    let is_written = |place| {
        let mut uses = finder.uses.iter();
        uses.any(|element| element.is_mutating && element.indexed_place == place)
    };
    let uses = finder.uses.iter();
    let mut places: Vec<_> = uses.map(|element| element.indexed_place).collect();
    places.sort_by_key(|place| is_written(*place));
    places
        .into_iter()
        .find_map(|place| slice_access(tcx, body, place, is_written(place)))
}

/// Moves the statement or terminator at `location` and what follows it in its block to a new block,
/// which it returns. The caller gives the old block its terminator.
fn split_block(body: &mut Body<'_>, location: mir::Location) -> BasicBlock {
    let blocks = body.basic_blocks.as_mut();
    let data = &mut blocks[location.block];
    let rest = mir::BasicBlockData::new_stmts(
        data.statements.split_off(location.statement_index),
        data.terminator.take(),
        data.is_cleanup,
    );
    blocks.push(rest)
}

/// Reads the length a bounds check compares with from the reference to the sequence, as
/// `InstSimplify` does and Thrust reads MIR without it: `_raw = &raw const (fake) (*r)` and
/// `_len = PtrMetadata(move _raw)` become `_len = PtrMetadata(copy r)`. No access is left that the
/// check guards (the element is never read, or it is a read of a two-phase borrow's reserved place,
/// redirected to the borrow), so the check stays as it is.
fn read_length_through_reference<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mut Body<'tcx>,
    bounds_check: &BoundsCheck<'tcx>,
) {
    let block = bounds_check.block;
    let mut fake_raw_pointers = Vec::new();
    for statement in &body.basic_blocks[block].statements {
        let Some((lhs, Rvalue::RawPtr(mir::RawPtrKind::FakeForPtrMetadata, place))) =
            statement.kind.as_assign()
        else {
            continue;
        };
        let (Some(local), Some((&mir::PlaceElem::Deref, outer))) =
            (lhs.as_local(), place.projection.split_last())
        else {
            continue;
        };
        let reference = mir::Place {
            local: place.local,
            projection: tcx.mk_place_elems(outer),
        };
        fake_raw_pointers.push((local, reference));
    }
    for statement in body.basic_blocks.as_mut()[block].statements.iter_mut() {
        let StatementKind::Assign(assign) = &mut statement.kind else {
            continue;
        };
        let Rvalue::UnaryOp(mir::UnOp::PtrMetadata, operand) = &mut assign.1 else {
            continue;
        };
        let raw = operand.place().and_then(|place| place.as_local());
        if let Some((_, reference)) = fake_raw_pointers
            .iter()
            .find(|(local, _)| Some(*local) == raw)
        {
            *operand = Operand::Copy(*reference);
        }
    }
    for (local, _) in fake_raw_pointers {
        if is_read(body, local) {
            continue;
        }
        for statement in &mut body.basic_blocks.as_mut()[block].statements {
            if statement
                .kind
                .as_assign()
                .is_some_and(|(lhs, _)| lhs.local == local)
            {
                statement.kind = StatementKind::Nop;
            }
        }
    }
}

/// Recognizes the bounds-check terminator and records the simple local used as the index.
fn find_bounds_check<'tcx>(body: &Body<'tcx>, block: BasicBlock) -> Option<BoundsCheck<'tcx>> {
    let terminator = body.basic_blocks[block].terminator.as_ref()?;
    let TerminatorKind::Assert {
        cond,
        msg,
        target,
        unwind,
        ..
    } = &terminator.kind
    else {
        return None;
    };
    let mir::AssertMessage::BoundsCheck { len, index } = &**msg else {
        return None;
    };
    let index_place = index.place()?;
    if !index_place.projection.is_empty() {
        return None;
    }

    Some(BoundsCheck {
        block,
        condition_local: cond
            .place()
            .filter(|place| place.projection.is_empty())
            .map(|place| place.local),
        len: len.clone(),
        index_local: index_place.local,
        target: *target,
        unwind: *unwind,
        source_info: terminator.source_info,
    })
}

/// The blocks that the bounds check's target dominates and reaches up to the next bounds check of
/// the same index, in depth-first order. The block that ends in that check belongs to the region, for
/// the statements before the check, but the blocks after it are reached through the call that
/// the check is reconstructed into.
fn access_region(body: &Body<'_>, bounds_check: &BoundsCheck<'_>) -> Vec<BasicBlock> {
    let rechecks_index = |block: BasicBlock| {
        let terminator = body.basic_blocks[block].terminator();
        let TerminatorKind::Assert { msg, .. } = &terminator.kind else {
            return false;
        };
        let mir::AssertMessage::BoundsCheck { index, .. } = &**msg else {
            return false;
        };
        index.place().is_some_and(|place| {
            place.projection.is_empty() && place.local == bounds_check.index_local
        })
    };
    let dominators = body.basic_blocks.dominators();
    let mut region = Vec::new();
    let mut stack = vec![bounds_check.target];
    while let Some(block) = stack.pop() {
        if block == bounds_check.block
            || region.contains(&block)
            || !dominators.dominates(bounds_check.target, block)
        {
            continue;
        }
        region.push(block);
        if rechecks_index(block) {
            continue;
        }
        stack.extend(body.basic_blocks[block].terminator().successors());
    }
    region
}

/// Whether `check` compares the index of the element `indexed` with the length of the sequence it
/// belongs to: a slice whose length the check reads ([`checked_slice`]), or an array as long as the
/// constant the check compares with, which does not name the array.
fn is_checked_by<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    check: &BoundsCheck<'tcx>,
    indexed: mir::Place<'tcx>,
) -> bool {
    let Some((sequence, elem)) = indexed.as_ref().last_projection() else {
        return false;
    };
    if elem != mir::PlaceElem::Index(check.index_local) {
        return false;
    }
    match sequence.ty(&body.local_decls, tcx).ty.kind() {
        mir_ty::TyKind::Slice(_) => {
            checked_slice(tcx, body, check).is_some_and(|slice| slice.as_ref() == sequence)
        }
        mir_ty::TyKind::Array(_, len) => check.len.constant().is_some_and(|checked| {
            let len = mir::Const::Ty(tcx.types.usize, *len);
            let value = len.try_to_scalar_int();
            checked.const_ == len || value.is_some() && checked.const_.try_to_scalar_int() == value
        }),
        _ => false,
    }
}

/// The slice whose length `check` compares its index with. `None` when the check's block does not
/// read the length, or when the place may name another slice at the end of the block, where the
/// call that replaces the check reads it.
fn checked_slice<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    check: &BoundsCheck<'tcx>,
) -> Option<mir::Place<'tcx>> {
    let statements = &body.basic_blocks[check.block].statements;
    let (len_read, len) = last_assignment(statements, check.len.place()?.as_local()?)?;
    let Rvalue::UnaryOp(mir::UnOp::PtrMetadata, pointer) = len else {
        return None;
    };
    let pointer = pointer.place()?;
    let raw_pointer = pointer
        .as_local()
        .and_then(|local| last_assignment(&statements[..len_read], local));
    let (read, slice) = match raw_pointer {
        Some((read, Rvalue::RawPtr(_, slice))) => (read, *slice),
        _ => (len_read, tcx.mk_place_deref(pointer)),
    };
    let is_repointed = statements[read + 1..]
        .iter()
        .filter_map(|statement| statement.kind.as_assign())
        .any(|(lhs, _)| lhs.local == slice.local);
    (!is_repointed).then_some(slice)
}

/// The last assignment to `local` in `statements`: its position and the value.
fn last_assignment<'a, 'tcx>(
    statements: &'a [mir::Statement<'tcx>],
    local: Local,
) -> Option<(usize, &'a Rvalue<'tcx>)> {
    let assignments = statements.iter().enumerate().rev();
    assignments
        .filter_map(|(position, statement)| Some((position, statement.kind.as_assign()?)))
        .find(|(_, (lhs, _))| lhs.as_local() == Some(local))
        .map(|(position, (_, value))| (position, value))
}

/// Finds the first element in `region` that the bounds check guards, and the statements and
/// terminators there that use it.
fn find_slice_access<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    bounds_check: &BoundsCheck<'tcx>,
    region: &[BasicBlock],
) -> Option<(SliceAccess<'tcx>, Vec<mir::Location>)> {
    use mir::visit::Visitor as _;

    let mut finder = ElementUseFinder {
        tcx,
        uses: Vec::new(),
    };
    for &block in region {
        finder.visit_basic_block_data(block, &body.basic_blocks[block]);
    }
    let checked = finder
        .uses
        .iter()
        .map(|element| element.indexed_place)
        .find(|place| is_checked_by(tcx, body, bounds_check, *place))?;
    finder
        .uses
        .retain(|element| element.indexed_place == checked);
    let mutable = finder.uses.iter().any(|element| element.is_mutating);
    let access = slice_access(tcx, body, checked, mutable)?;
    let locations = finder.uses.iter().map(|element| element.location);
    Some((access, locations.collect()))
}

/// The access to `indexed_place`, which ends in an index.
fn slice_access<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    indexed_place: mir::Place<'tcx>,
    mutable: bool,
) -> Option<SliceAccess<'tcx>> {
    // The indexed place has the shape `receiver.*[index]` of a slice, whose dereference and
    // index are stripped to recover the reference passed to `Index::index` or
    // `IndexMut::index_mut`, or `array[index]`, whose array is borrowed and unsized to a slice.
    let mut receiver_projection = indexed_place.projection.as_slice().to_vec();
    let Some(mir::PlaceElem::Index(index)) = receiver_projection.pop() else {
        return None;
    };
    let base = mir::Place {
        local: indexed_place.local,
        projection: tcx.mk_place_elems(&receiver_projection),
    };
    if let mir_ty::TyKind::Array(elem_ty, _) = base.ty(&body.local_decls, tcx).ty.kind() {
        return Some(SliceAccess {
            indexed_place,
            index,
            receiver: base,
            receiver_is_array: true,
            receiver_mutability: mutability_of(mutable),
            slice_ty: Ty::new_slice(tcx, *elem_ty),
            elem_ty: *elem_ty,
            mutable,
        });
    }
    if receiver_projection.pop() != Some(mir::PlaceElem::Deref) {
        return None;
    }
    let receiver = mir::Place {
        local: indexed_place.local,
        projection: tcx.mk_place_elems(&receiver_projection),
    };
    let mir_ty::TyKind::Ref(_, slice_ty, receiver_mutability) =
        receiver.ty(&body.local_decls, tcx).ty.kind()
    else {
        return None;
    };
    let mir_ty::TyKind::Slice(elem_ty) = slice_ty.kind() else {
        return None;
    };
    if mutable && !receiver_mutability.is_mut() {
        return None;
    }

    Some(SliceAccess {
        indexed_place,
        index,
        receiver,
        receiver_is_array: false,
        receiver_mutability: *receiver_mutability,
        slice_ty: *slice_ty,
        elem_ty: *elem_ty,
        mutable,
    })
}

fn mutability_of(mutable: bool) -> mir_ty::Mutability {
    if mutable {
        mir_ty::Mutability::Mut
    } else {
        mir_ty::Mutability::Not
    }
}

fn reconstruct_access<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mut Body<'tcx>,
    bounds_check: BoundsCheck<'tcx>,
    access: SliceAccess<'tcx>,
    uses: &[mir::Location],
) {
    let site = CallSite {
        block: bounds_check.block,
        target: bounds_check.target,
        unwind: bounds_check.unwind,
        source_info: bounds_check.source_info,
    };
    let result_local = insert_index_call(tcx, body, &access, &site);
    replace_place_at(body, tcx, uses, access.indexed_place, result_local);
    remove_bounds_check_setup(body, &bounds_check);
}

/// Replaces `from` with the dereference of `result` in the statements and terminators at
/// `locations`.
fn replace_place_at<'tcx>(
    body: &mut Body<'tcx>,
    tcx: TyCtxt<'tcx>,
    locations: &[mir::Location],
    from: mir::Place<'tcx>,
    result: Local,
) {
    replace_place_with(
        body,
        tcx,
        locations,
        from,
        tcx.mk_place_deref(result.into()),
    );
}

/// Replaces `from` with `to` in the statements and terminators at `locations`.
fn replace_place_with<'tcx>(
    body: &mut Body<'tcx>,
    tcx: TyCtxt<'tcx>,
    locations: &[mir::Location],
    from: mir::Place<'tcx>,
    to: mir::Place<'tcx>,
) {
    let mut replacer = analyze::ReplacePlacesVisitor::with_replacement(tcx, from, to);
    for location in locations {
        let data = &mut body.basic_blocks.as_mut()[location.block];
        match data.statements.get_mut(location.statement_index) {
            Some(statement) => replacer.visit_statement(statement),
            None => replacer.visit_terminator(data.terminator_mut()),
        }
    }
}

/// Puts the `Index::index` or `IndexMut::index_mut` call for the access at `site` and returns the
/// local that holds the call's result.
fn insert_index_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mut Body<'tcx>,
    access: &SliceAccess<'tcx>,
    site: &CallSite,
) -> Local {
    let mutable = access.mutable;
    let region = mir_ty::Region::new_from_kind(tcx, mir_ty::RegionKind::ReErased);
    let result_ty = mir_ty::Ty::new_ref(tcx, region, access.elem_ty, mutability_of(mutable));
    let result_local = body
        .local_decls
        .push(mir::LocalDecl::new(result_ty, site.source_info.span).immutable());
    let receiver = receiver_operand(tcx, body, access, site, region);

    let (lang_item, method_name) = if mutable {
        (LangItem::IndexMut, sym::index_mut)
    } else {
        (LangItem::Index, sym::index)
    };
    let method = lang_item_method(tcx, lang_item, method_name);
    let args = tcx.mk_args(&[access.slice_ty.into(), tcx.types.usize.into()]);
    let func = super::fn_operand(tcx, method, args, site.source_info.span);
    let call_args = [receiver, Operand::Copy(access.index.into())]
        .into_iter()
        .map(|node| Spanned {
            node,
            span: site.source_info.span,
        })
        .collect::<Vec<_>>()
        .into_boxed_slice();

    body.basic_blocks.as_mut()[site.block].terminator = Some(mir::Terminator {
        source_info: site.source_info,
        kind: TerminatorKind::Call {
            func,
            args: call_args,
            destination: result_local.into(),
            target: Some(site.target),
            unwind: site.unwind,
            call_source: mir::CallSource::Normal,
            fn_span: site.source_info.span,
        },
    });
    tracing::trace!(?result_local, ?method, "slice indexing call inserted");
    result_local
}

/// Builds the receiver operand, inserting at the end of the block of `site` a shared reborrow when
/// indexing through `&mut [T]`.
fn receiver_operand<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mut Body<'tcx>,
    access: &SliceAccess<'tcx>,
    site: &CallSite,
    region: mir_ty::Region<'tcx>,
) -> Operand<'tcx> {
    if access.receiver_is_array {
        return array_receiver_operand(tcx, body, access, site, region);
    }
    if !access.mutable && access.receiver_mutability.is_mut() {
        let ty = mir_ty::Ty::new_ref(tcx, region, access.slice_ty, mir_ty::Mutability::Not);
        let local = body
            .local_decls
            .push(mir::LocalDecl::new(ty, site.source_info.span).immutable());
        body.basic_blocks.as_mut()[site.block]
            .statements
            .push(mir::Statement::new(
                site.source_info,
                StatementKind::Assign(Box::new((
                    local.into(),
                    Rvalue::Ref(
                        region,
                        mir::BorrowKind::Shared,
                        tcx.mk_place_deref(access.receiver),
                    ),
                ))),
            ));
        Operand::Copy(local.into())
    } else if access.mutable {
        Operand::Move(access.receiver)
    } else {
        Operand::Copy(access.receiver)
    }
}

/// Borrows the indexed array at the end of the block of `site` and unsizes the borrow to a slice
/// reference, as `array[index]` does through `[T; N]`'s `Index` impl.
fn array_receiver_operand<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mut Body<'tcx>,
    access: &SliceAccess<'tcx>,
    site: &CallSite,
    region: mir_ty::Region<'tcx>,
) -> Operand<'tcx> {
    let span = site.source_info.span;
    let mutability = mutability_of(access.mutable);
    let array_ref_ty = Ty::new_ref(
        tcx,
        region,
        access.receiver.ty(&body.local_decls, tcx).ty,
        mutability,
    );
    let slice_ref_ty = Ty::new_ref(tcx, region, access.slice_ty, mutability);
    let array_ref = body
        .local_decls
        .push(mir::LocalDecl::new(array_ref_ty, span).immutable());
    let slice_ref = body
        .local_decls
        .push(mir::LocalDecl::new(slice_ref_ty, span).immutable());
    let borrow_kind = if access.mutable {
        mir::BorrowKind::Mut {
            kind: mir::MutBorrowKind::Default,
        }
    } else {
        mir::BorrowKind::Shared
    };
    let unsize = mir::CastKind::PointerCoercion(
        mir_ty::adjustment::PointerCoercion::Unsize,
        mir::CoercionSource::Implicit,
    );
    let statements = [
        (array_ref, Rvalue::Ref(region, borrow_kind, access.receiver)),
        (
            slice_ref,
            Rvalue::Cast(unsize, Operand::Move(array_ref.into()), slice_ref_ty),
        ),
    ];
    for (local, rvalue) in statements {
        body.basic_blocks.as_mut()[site.block]
            .statements
            .push(mir::Statement::new(
                site.source_info,
                StatementKind::Assign(Box::new((local.into(), rvalue))),
            ));
    }
    Operand::Move(slice_ref.into())
}

/// Removes the MIR temporaries that only supported the now-replaced bounds check.
///
/// One that is still read elsewhere is kept: the length may be read from the program's own reference
/// to the slice (`PtrMetadata(copy r)`), which is assigned in this block if it is made there.
fn remove_bounds_check_setup<'tcx>(body: &mut Body<'tcx>, bounds_check: &BoundsCheck<'tcx>) {
    // Ordered so that each local's readers among these come before it: the condition reads the
    // length, which reads the `PtrMetadata` operand.
    let mut lowered_locals: Vec<_> = bounds_check.condition_local.into_iter().collect();
    if let Some(len_place) = bounds_check
        .len
        .place()
        .filter(|place| place.projection.is_empty())
    {
        lowered_locals.push(len_place.local);
        for statement in &body.basic_blocks[bounds_check.block].statements {
            let Some((lhs, Rvalue::UnaryOp(mir::UnOp::PtrMetadata, operand))) =
                statement.kind.as_assign()
            else {
                continue;
            };
            if lhs.local == len_place.local {
                if let Some(raw_place) = operand.place().filter(|place| place.projection.is_empty())
                {
                    lowered_locals.push(raw_place.local);
                }
            }
        }
    }

    for local in lowered_locals {
        if is_read(body, local) {
            tracing::trace!(?local, "keeping bounds-check temporary that is still read");
            continue;
        }
        tracing::trace!(?local, "removing replaced bounds-check temporary");
        for statement in &mut body.basic_blocks.as_mut()[bounds_check.block].statements {
            if statement
                .kind
                .as_assign()
                .is_some_and(|(lhs, _)| lhs.local == local)
            {
                statement.kind = StatementKind::Nop;
            }
        }
    }
}

/// Whether any statement or terminator in `body` uses `local` other than by assigning to it.
fn is_read(body: &Body<'_>, local: Local) -> bool {
    use mir::visit::Visitor as _;

    let mut finder = ReadFinder {
        local,
        found: false,
    };
    for (block, data) in body.basic_blocks.iter_enumerated() {
        finder.visit_basic_block_data(block, data);
    }
    finder.found
}

/// Whether a call of `func` is the mutable borrow of an element, as [`reconstruct`] writes it.
pub fn is_element_borrow<'tcx>(tcx: TyCtxt<'tcx>, func: &Operand<'tcx>) -> bool {
    let index_mut = lang_item_method(tcx, LangItem::IndexMut, sym::index_mut);
    func.const_fn_def()
        .is_some_and(|(callee, _)| callee == index_mut)
}

fn lang_item_method(tcx: TyCtxt<'_>, item: LangItem, name: Symbol) -> DefId {
    let trait_id = tcx.lang_items().get(item).unwrap();
    tcx.associated_items(trait_id)
        .in_definition_order()
        .find(|item| item.name() == name && item.namespace() == Namespace::ValueNS)
        .unwrap()
        .def_id
}

#[cfg(test)]
mod tests;
