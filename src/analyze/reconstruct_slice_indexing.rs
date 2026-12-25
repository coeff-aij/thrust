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
    /// The place up to its first index: an element that is not reached through another one.
    indexed_place: mir::Place<'tcx>,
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
        _: mir::Location,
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

/// Finds, in what it visits, a use of the element at `index` of an array of length `len`, and a
/// write to `index`.
struct ArrayUseFinder<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    body: &'a Body<'tcx>,
    len: mir::Const<'tcx>,
    index: Local,
    is_used: bool,
    is_index_written: bool,
}

impl<'tcx> mir::visit::Visitor<'tcx> for ArrayUseFinder<'_, 'tcx> {
    fn visit_place(
        &mut self,
        place: &mir::Place<'tcx>,
        context: mir::visit::PlaceContext,
        location: mir::Location,
    ) {
        self.is_used |= place.iter_projections().any(|(sequence, elem)| {
            let ty = sequence.ty(&self.body.local_decls, self.tcx).ty;
            elem == mir::PlaceElem::Index(self.index) && self.is_array_of_len(ty)
        });
        self.super_place(place, context, location);
    }

    fn visit_local(&mut self, local: Local, context: mir::visit::PlaceContext, _: mir::Location) {
        self.is_index_written |= local == self.index && context.is_mutating_use();
    }
}

impl<'tcx> ArrayUseFinder<'_, 'tcx> {
    fn is_array_of_len(&self, ty: Ty<'tcx>) -> bool {
        let mir_ty::TyKind::Array(_, len) = ty.kind() else {
            return false;
        };
        let len = mir::Const::Ty(self.tcx.types.usize, *len);
        let value = len.try_to_scalar_int();
        self.len == len || value.is_some() && self.len.try_to_scalar_int() == value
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
/// The bounds check stays, with its own obligation, except the one of an array that the call for a
/// use makes again ([`remove_array_check_made_by_use`]). An element is read where it is used, not at
/// its check: a match guard or an index expression that runs between the two may write it, as in
///
/// ```text
/// match v[i] { _ if { v[j] = 7; false } => 0, x => x }
/// ```
///
/// where the last arm reads what the guard wrote.
pub fn reconstruct<'tcx>(tcx: TyCtxt<'tcx>, body: &mut Body<'tcx>) {
    for block in body.basic_blocks.indices() {
        read_length_through_reference(tcx, body, block);
        remove_array_check_made_by_use(tcx, body, block);
    }
    call_index_where_used(tcx, body);
}

/// Removes the bounds check that ends `block` if it is the check of an array and the `index` call
/// for a use makes it again.
///
/// The check compares the index with the `N` of the type `[T; N]`, the call with the length of the
/// array. They are one number, but Thrust does not know that of every array: not of one in a tuple
/// or in a slice, nor where `N` is a parameter of a trait impl or of the function around a closure.
/// A contract that bounds the index by the length of such an array proves the call, not the check.
fn remove_array_check_made_by_use<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mut Body<'tcx>,
    block: BasicBlock,
) {
    let terminator = body.basic_blocks[block].terminator();
    let TerminatorKind::Assert { msg, target, .. } = &terminator.kind else {
        return;
    };
    let mir::AssertMessage::BoundsCheck { len, index } = &**msg else {
        return;
    };
    let index = index.place().and_then(|place| place.as_local());
    let (Some(len), Some(index), target) = (len.constant(), index, *target) else {
        return;
    };
    if is_array_always_used(tcx, body, target, len.const_, index) {
        body.basic_blocks.as_mut()[block].terminator_mut().kind = TerminatorKind::Goto { target };
    }
}

/// Whether the element at `index` of an array of length `len` is used on the only path from the
/// start of `block`, before `index` is written. The path ends at a branch or a call, which may not
/// reach the use.
fn is_array_always_used<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    mut block: BasicBlock,
    len: mir::Const<'tcx>,
    index: Local,
) -> bool {
    for _ in body.basic_blocks.indices() {
        let data = &body.basic_blocks[block];
        for statement_index in 0..=data.statements.len() {
            let mut finder = ArrayUseFinder {
                tcx,
                body,
                len,
                index,
                is_used: false,
                is_index_written: false,
            };
            let location = mir::Location {
                block,
                statement_index,
            };
            analyze::two_phase_borrow::visit_location(body, &mut finder, location);
            if finder.is_used || finder.is_index_written {
                return finder.is_used;
            }
        }
        let (TerminatorKind::Assert { target, .. } | TerminatorKind::Goto { target }) =
            data.terminator().kind
        else {
            return false;
        };
        block = target;
    }
    false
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
