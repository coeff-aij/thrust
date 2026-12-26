use rustc_middle::mir::{BasicBlock, Body, Operand, Rvalue, TerminatorKind};
use rustc_span::source_map::Spanned;

use super::{lang_item_method, reconstruct};
use crate::analyze::test_mir::with_optimized_mir;

struct ReconstructedCall<'a, 'tcx> {
    block: BasicBlock,
    args: &'a [Spanned<Operand<'tcx>>],
}

fn find_call<'a, 'tcx>(
    body: &'a Body<'tcx>,
    def_id: rustc_span::def_id::DefId,
) -> ReconstructedCall<'a, 'tcx> {
    let mut calls = body
        .basic_blocks
        .iter_enumerated()
        .filter_map(|(block, data)| {
            let TerminatorKind::Call { func, args, .. } = &data.terminator().kind else {
                return None;
            };
            func.const_fn_def()
                .is_some_and(|(called, _)| called == def_id)
                .then_some(ReconstructedCall { block, args })
        });
    let call = calls.next().expect("expected reconstructed call");
    assert!(
        calls.next().is_none(),
        "expected exactly one reconstructed call"
    );
    call
}

#[test]
fn reconstructs_shared_slice_indexing() {
    with_optimized_mir(
        &[],
        "pub fn test(slice: &[i32], index: usize) -> i32 { slice[index] }",
        "test",
        |tcx, mut body| {
            let (receiver, index) = {
                let mut params = body.args_iter();
                (params.next().unwrap(), params.next().unwrap())
            };
            reconstruct(tcx, &mut body);
            let index_method = lang_item_method(
                tcx,
                rustc_hir::lang_items::LangItem::Index,
                rustc_span::sym::index,
            );
            let call = find_call(&body, index_method);
            assert_eq!(call.args.len(), 2);
            assert_eq!(call.args[0].node, Operand::Copy(receiver.into()));
            assert_eq!(call.args[1].node, Operand::Copy(index.into()));
        },
    );
}

#[test]
fn reconstructs_mutable_slice_indexing() {
    with_optimized_mir(
        &[],
        "pub fn test(slice: &mut [i32], index: usize) -> i32 { slice[index] += 1; slice[index] }",
        "test",
        |tcx, mut body| {
            let (receiver, index) = {
                let mut params = body.args_iter();
                (params.next().unwrap(), params.next().unwrap())
            };
            reconstruct(tcx, &mut body);
            let index_mut = lang_item_method(
                tcx,
                rustc_hir::lang_items::LangItem::IndexMut,
                rustc_span::sym::index_mut,
            );
            let index_method = lang_item_method(
                tcx,
                rustc_hir::lang_items::LangItem::Index,
                rustc_span::sym::index,
            );
            let mutable_call = find_call(&body, index_mut);
            assert_eq!(mutable_call.args.len(), 2);
            assert_eq!(mutable_call.args[0].node, Operand::Move(receiver.into()));
            assert_eq!(mutable_call.args[1].node, Operand::Copy(index.into()));

            let shared_call = find_call(&body, index_method);
            assert_eq!(shared_call.args.len(), 2);
            let Operand::Copy(shared_receiver) = &shared_call.args[0].node else {
                panic!("shared indexing receiver must be copied");
            };
            assert!(shared_receiver.projection.is_empty());
            assert_eq!(shared_call.args[1].node, Operand::Copy(index.into()));
            let (_, reborrow) = body.basic_blocks[shared_call.block]
                .statements
                .iter()
                .filter_map(|statement| statement.kind.as_assign())
                .find(|(place, _)| place.local == shared_receiver.local)
                .expect("shared receiver reborrow was not inserted");
            assert!(matches!(
                reborrow,
                Rvalue::Ref(_, rustc_middle::mir::BorrowKind::Shared, referent)
                    if *referent == tcx.mk_place_deref(receiver.into())
            ));
        },
    );
}

#[test]
fn reconstructs_shared_indexing_through_mutable_slice() {
    with_optimized_mir(
        &[],
        "pub fn test(slice: &mut [i32], index: usize) -> i32 { slice[index] }",
        "test",
        |tcx, mut body| {
            let (receiver, index) = {
                let mut params = body.args_iter();
                (params.next().unwrap(), params.next().unwrap())
            };
            reconstruct(tcx, &mut body);
            let index_method = lang_item_method(
                tcx,
                rustc_hir::lang_items::LangItem::Index,
                rustc_span::sym::index,
            );
            let call = find_call(&body, index_method);
            assert_eq!(call.args.len(), 2);
            let Operand::Copy(shared_receiver) = &call.args[0].node else {
                panic!("shared indexing receiver must be copied");
            };
            assert!(shared_receiver.projection.is_empty());
            assert_eq!(call.args[1].node, Operand::Copy(index.into()));
            let (_, reborrow) = body.basic_blocks[call.block]
                .statements
                .iter()
                .filter_map(|statement| statement.kind.as_assign())
                .find(|(place, _)| place.local == shared_receiver.local)
                .expect("shared receiver reborrow was not inserted");
            assert!(matches!(
                reborrow,
                Rvalue::Ref(_, rustc_middle::mir::BorrowKind::Shared, referent)
                    if *referent == tcx.mk_place_deref(receiver.into())
            ));
        },
    );
}
