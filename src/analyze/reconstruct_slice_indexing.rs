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
    source_info: mir::SourceInfo,
}

/// A use of an element of a slice or an array.
struct ElementUse<'tcx> {
    place: mir::Place<'tcx>,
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
            place: *place,
            indexed_place: mir::Place {
                local: place.local,
                projection: self.tcx.mk_place_elems(&elems[..=first_index]),
            },
            location,
            is_mutating: context.is_mutating_use(),
        });
    }
}

/// The bounds check of an array, which rustc has compare the index with the constant that is the
/// length in the type.
struct ArrayCheck<'tcx> {
    condition: Local,
    index: Local,
    len: mir::Const<'tcx>,
}

/// Collects the places assigned in what it visits, a local with the place it becomes a copy of, if
/// it becomes one.
#[derive(Default)]
struct AssignmentFinder<'tcx> {
    assignments: Vec<(mir::Place<'tcx>, Option<mir::Place<'tcx>>)>,
}

impl<'tcx> mir::visit::Visitor<'tcx> for AssignmentFinder<'tcx> {
    fn visit_assign(&mut self, place: &mir::Place<'tcx>, rvalue: &Rvalue<'tcx>, _: mir::Location) {
        let copied = match rvalue {
            Rvalue::CopyForDeref(source) | Rvalue::Use(Operand::Copy(source)) => Some(*source),
            _ => None,
        };
        let copied = copied.filter(|_| place.as_local().is_some());
        self.assignments.push((*place, copied));
    }

    fn visit_place(
        &mut self,
        place: &mir::Place<'tcx>,
        context: mir::visit::PlaceContext,
        _: mir::Location,
    ) {
        if context.is_place_assignment() {
            self.assignments.push((*place, None));
        }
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
/// This reconstruction puts an `Index::index` or `IndexMut::index_mut` call right before each
/// statement or terminator that uses an element, and rewrites the element to dereference the call's
/// result:
///
/// ```text
///     bb1: {
///         _5 = <[i32] as Index<usize>>::index(copy _1, copy _2)
///             -> [return: bb2, unwind continue];
///     }
///
///     bb2: {
///         _0 = copy (*_5);
///         return;
///     }
/// ```
///
/// The analyzer therefore applies the registered trait-method type and remains independent of
/// the model selected for slices.
///
/// The bounds check stays, with its own obligation; the one of an array asks the length of the array
/// ([`compare_with_array_length`]). An element is read where it is used, not at its check: a match
/// guard or an index expression that runs between the two may write it, as in
///
/// ```text
/// match v[i] { _ if { v[j] = 7; false } => 0, x => x }
/// ```
///
/// where the last arm reads what the guard wrote.
pub fn reconstruct<'tcx>(tcx: TyCtxt<'tcx>, body: &mut Body<'tcx>) {
    for block in body.basic_blocks.indices() {
        read_length_through_reference(tcx, body, block);
    }
    for (comparison, array) in guarded_arrays(tcx, body) {
        compare_with_array_length(tcx, body, comparison, array);
    }
    call_index_where_used(tcx, body);
}

/// The checks of arrays in `body` that tell the array they guard ([`guarded_array`]): where each
/// compares the index, and the array.
fn guarded_arrays<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
) -> Vec<(mir::Location, mir::Place<'tcx>)> {
    use mir::visit::Visitor as _;

    let mut finder = ElementUseFinder {
        tcx,
        uses: Vec::new(),
    };
    for (block, data) in mir::traversal::preorder(body) {
        finder.visit_basic_block_data(block, data);
    }
    let blocks = body.basic_blocks.indices();
    let guarded = blocks.filter_map(|block| {
        let check = array_check(body, block)?;
        let comparison = comparison_in(body, block, check.condition)?;
        let array = guarded_array(tcx, body, &finder.uses, &check, comparison)?;
        Some((comparison, array))
    });
    guarded.collect()
}

/// The check that ends `block`, if it is one of an array.
fn array_check<'tcx>(body: &Body<'tcx>, block: BasicBlock) -> Option<ArrayCheck<'tcx>> {
    let TerminatorKind::Assert { cond, msg, .. } = &body.basic_blocks[block].terminator().kind
    else {
        return None;
    };
    let mir::AssertMessage::BoundsCheck { len, index } = &**msg else {
        return None;
    };
    Some(ArrayCheck {
        condition: cond.place()?.as_local()?,
        index: index.place()?.as_local()?,
        len: len.constant()?.const_,
    })
}

/// The comparison in `block` that `condition` holds. An optimized check may take its condition from
/// an equal one in another block.
fn comparison_in(body: &Body<'_>, block: BasicBlock, condition: Local) -> Option<mir::Location> {
    let is_comparison = |statement: &mir::Statement<'_>| {
        let assign = statement.kind.as_assign();
        assign.is_some_and(|(lhs, rvalue)| {
            lhs.as_local() == Some(condition)
                && matches!(rvalue, Rvalue::BinaryOp(mir::BinOp::Lt, _))
        })
    };
    let statements = &body.basic_blocks[block].statements;
    Some(mir::Location {
        block,
        statement_index: statements.iter().rposition(is_comparison)?,
    })
}

/// The array that `check`, with its condition from `comparison`, guards an access of, one of `uses`
/// that the check dominates, as a place that holds it at the comparison already. `None` when the use
/// does not tell such a place.
fn guarded_array<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    uses: &[ElementUse<'tcx>],
    check: &ArrayCheck<'tcx>,
    comparison: mir::Location,
) -> Option<mir::Place<'tcx>> {
    let dominators = body.basic_blocks.dominators();
    let assert = body.terminator_loc(comparison.block);
    let is_same_check = |location: &&mir::Location| {
        **location == body.terminator_loc(location.block)
            && array_check(body, location.block)
                .is_some_and(|other| other.index == check.index && other.len == check.len)
    };
    let is_guarded = |sequence: mir::PlaceRef<'tcx>, elem| {
        elem == mir::PlaceElem::Index(check.index)
            && is_array_of_len(tcx, sequence.ty(&body.local_decls, tcx).ty, check.len)
    };
    let mut guarded_uses = uses
        .iter()
        .filter(|element| assert.dominates(element.location, dominators));
    guarded_uses.find_map(|element| {
        let between =
            analyze::two_phase_borrow::locations_between(body, comparison, element.location);
        // The elements of a place are checked from the outside in, so the last of these checks,
        // `check` or one after it, is of the innermost.
        let later_checks = between.iter().filter(is_same_check).count() - 1;
        let from_inside = element.place.iter_projections().rev();
        let (array, _) = from_inside
            .filter(|(sequence, elem)| is_guarded(*sequence, *elem))
            .nth(later_checks)?;
        place_before(tcx, body, &between, array.to_place(tcx))
    })
}

fn is_array_of_len<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>, len: mir::Const<'tcx>) -> bool {
    let mir_ty::TyKind::Array(_, ty_len) = ty.kind() else {
        return false;
    };
    let ty_len = mir::Const::Ty(tcx.types.usize, *ty_len);
    let value = ty_len.try_to_scalar_int();
    ty_len == len || value.is_some() && value == len.try_to_scalar_int()
}

/// The place that holds, before the statements and terminators at `locations`, an array that `place`
/// holds after them: `place` itself when none of them assigns it, a place it is a part of, or an
/// index in it, and the place copied when all they assign of these is a local that becomes a copy.
///
/// An assignment to a part of the array, or to another field of what holds it, leaves the array
/// there. An array in a variant of an enum, or in an element that a slice pattern takes, may not be
/// there before the test for it, so there is no place when `locations` have a test.
fn place_before<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    locations: &[mir::Location],
    mut place: mir::Place<'tcx>,
) -> Option<mir::Place<'tcx>> {
    let mut finder = AssignmentFinder::default();
    for location in locations {
        analyze::two_phase_borrow::visit_location(body, &mut finder, *location);
    }
    let assignments = finder.assignments;
    // The assignments to `place` or to a place it is a part of.
    let assignments_of = |place: mir::Place<'tcx>| {
        assignments.iter().filter(move |(assigned, _)| {
            let projection = place.projection.as_slice();
            assigned.local == place.local && projection.starts_with(assigned.projection)
        })
    };
    // More steps than there are assignments go in a circle.
    for _ in &assignments {
        let mut of_place = assignments_of(place);
        let Some((_, copied)) = of_place.next() else {
            break;
        };
        if of_place.next().is_some() {
            return None;
        }
        place = (*copied)?.project_deeper(place.projection, tcx);
    }
    // The check of an array tests neither a variant nor the length of a slice.
    let is_untested = locations.iter().all(|location| {
        *location != body.terminator_loc(location.block)
            || matches!(
                body.basic_blocks[location.block].terminator().kind,
                TerminatorKind::Goto { .. }
            )
            || array_check(body, location.block).is_some()
    });
    let is_there_before = |elem| match elem {
        mir::PlaceElem::Deref | mir::PlaceElem::Field(..) => true,
        mir::PlaceElem::Index(index) => assignments_of(index.into()).next().is_none(),
        // These are there only behind a test, which may be one of `locations`.
        mir::PlaceElem::Downcast(..)
        | mir::PlaceElem::ConstantIndex { .. }
        | mir::PlaceElem::Subslice { .. } => is_untested,
        _ => false,
    };
    let is_same = assignments_of(place).next().is_none();
    (is_same && place.projection.iter().all(is_there_before)).then_some(place)
}

/// Makes the check whose condition is assigned at `comparison` compare the index with the length of
/// `array`, the array it guards an access of.
///
/// rustc compares with the `N` of the type `[T; N]`. That is the length of every value of the type
/// there is at the check, so the question is the same; but Thrust does not know it of every array:
/// not of one in a tuple or in a slice, nor where `N` is a parameter of a trait impl or of the
/// function around a closure. A contract that bounds the index by the length of such an array says
/// nothing of `N`.
fn compare_with_array_length<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mut Body<'tcx>,
    comparison: mir::Location,
    array: mir::Place<'tcx>,
) {
    let source_info = *body.source_info(comparison);
    let (slice, borrow) = unsize_array(tcx, body, array, mir_ty::Mutability::Not, source_info);
    let len = body
        .local_decls
        .push(mir::LocalDecl::new(tcx.types.usize, source_info.span).immutable());
    let read_len = Rvalue::UnaryOp(mir::UnOp::PtrMetadata, Operand::Copy(slice.into()));
    let read_len = StatementKind::Assign(Box::new((len.into(), read_len)));

    let statements = &mut body.basic_blocks.as_mut()[comparison.block].statements;
    let compared = comparison.statement_index;
    if let StatementKind::Assign(assign) = &mut statements[compared].kind {
        if let Rvalue::BinaryOp(_, operands) = &mut assign.1 {
            operands.1 = Operand::Copy(len.into());
        }
    }
    let read_len = mir::Statement::new(source_info, read_len);
    statements.splice(compared..compared, borrow.into_iter().chain([read_len]));
}

/// Calls `index` or `index_mut` for each use of an element, right before the statement or terminator
/// that uses it.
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
            source_info,
        };
        let result_local = insert_index_call(tcx, body, &access, &site);
        replace_place_at_start(body, tcx, target, access.indexed_place, result_local);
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

/// Reads the length a bounds check in `block` compares with from the reference to the sequence, as
/// `InstSimplify` does and Thrust reads MIR without it: `_raw = &raw const (fake) (*r)` and
/// `_len = PtrMetadata(move _raw)` become `_len = PtrMetadata(copy r)`.
fn read_length_through_reference<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mut Body<'tcx>,
    block: BasicBlock,
) {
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

/// Replaces `from` with the dereference of `result` in the first statement of `block`, or in its
/// terminator when it has none.
fn replace_place_at_start<'tcx>(
    body: &mut Body<'tcx>,
    tcx: TyCtxt<'tcx>,
    block: BasicBlock,
    from: mir::Place<'tcx>,
    result: Local,
) {
    let to = tcx.mk_place_deref(result.into());
    let mut replacer = analyze::ReplacePlacesVisitor::with_replacement(tcx, from, to);
    let data = &mut body.basic_blocks.as_mut()[block];
    match data.statements.first_mut() {
        Some(statement) => replacer.visit_statement(statement),
        None => replacer.visit_terminator(data.terminator_mut()),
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
            unwind: mir::UnwindAction::Continue,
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
        let mutability = mutability_of(access.mutable);
        let (slice, borrow) =
            unsize_array(tcx, body, access.receiver, mutability, site.source_info);
        body.basic_blocks.as_mut()[site.block]
            .statements
            .extend(borrow);
        return Operand::Move(slice.into());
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

/// The statements that borrow `array` and unsize the borrow to a slice reference, as `array[index]`
/// does through `[T; N]`'s `Index` impl, with the local that holds the slice reference.
fn unsize_array<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mut Body<'tcx>,
    array: mir::Place<'tcx>,
    mutability: mir_ty::Mutability,
    source_info: mir::SourceInfo,
) -> (Local, [mir::Statement<'tcx>; 2]) {
    let span = source_info.span;
    let region = mir_ty::Region::new_from_kind(tcx, mir_ty::RegionKind::ReErased);
    let array_ty = array.ty(&body.local_decls, tcx).ty;
    let slice_ty = Ty::new_slice(tcx, array_ty.builtin_index().expect("an array"));
    let array_ref_ty = Ty::new_ref(tcx, region, array_ty, mutability);
    let slice_ref_ty = Ty::new_ref(tcx, region, slice_ty, mutability);
    let array_ref = body
        .local_decls
        .push(mir::LocalDecl::new(array_ref_ty, span).immutable());
    let slice_ref = body
        .local_decls
        .push(mir::LocalDecl::new(slice_ref_ty, span).immutable());
    let borrow_kind = if mutability.is_mut() {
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
        (array_ref, Rvalue::Ref(region, borrow_kind, array)),
        (
            slice_ref,
            Rvalue::Cast(unsize, Operand::Move(array_ref.into()), slice_ref_ty),
        ),
    ];
    let assign = |(local, rvalue): (Local, _)| {
        let assign = StatementKind::Assign(Box::new((local.into(), rvalue)));
        mir::Statement::new(source_info, assign)
    };
    (slice_ref, statements.map(assign))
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
