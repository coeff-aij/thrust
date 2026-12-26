use std::io::Write as _;
use std::sync::Mutex;

use rustc_driver::{Callbacks, Compilation};
use rustc_interface::interface::Compiler;
use rustc_middle::mir::{
    self, AssertMessage, BasicBlock, Body, Location, Operand, Rvalue, TerminatorKind,
};
use rustc_middle::ty::{self, TyCtxt};
use rustc_span::source_map::Spanned;

use super::{array_check, guarded_arrays, lang_item_method, place_before, reconstruct};

type MirInspector = dyn for<'tcx> FnOnce(TyCtxt<'tcx>, Body<'tcx>) + Send;

struct TestCallbacks {
    function_name: &'static str,
    inspect: Option<Box<MirInspector>>,
}

impl Callbacks for TestCallbacks {
    fn after_analysis<'tcx>(&mut self, _compiler: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        let local_def_id = tcx
            .mir_keys(())
            .iter()
            .copied()
            .filter(|local_def_id| tcx.def_kind(*local_def_id).is_fn_like())
            .find(|local_def_id| {
                tcx.item_name(local_def_id.to_def_id()).as_str() == self.function_name
            })
            .unwrap_or_else(|| panic!("function `{}` was not compiled", self.function_name));
        let body = tcx.optimized_mir(local_def_id.to_def_id()).clone();
        let inspect = self
            .inspect
            .take()
            .expect("MIR inspector was already called");
        inspect(tcx, body);
        Compilation::Stop
    }
}

fn with_optimized_mir(
    source: &str,
    function_name: &'static str,
    inspect: impl for<'tcx> FnOnce(TyCtxt<'tcx>, Body<'tcx>) + Send + 'static,
) {
    // rustc_driver installs process-global compiler state, so do not run embedded compilers in
    // parallel when the test harness executes these focused tests on different worker threads.
    static RUSTC_DRIVER: Mutex<()> = Mutex::new(());
    let _guard = RUSTC_DRIVER
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());

    let mut input = tempfile::Builder::new().suffix(".rs").tempfile().unwrap();
    input.write_all(source.as_bytes()).unwrap();
    let args = [
        "rustc".to_owned(),
        input.path().display().to_string(),
        "--crate-name=reconstruct_slice_indexing_test".to_owned(),
        "--crate-type=lib".to_owned(),
        "--edition=2021".to_owned(),
        "-Cdebug-assertions=off".to_owned(),
        "-Copt-level=2".to_owned(),
    ];
    let mut callbacks = TestCallbacks {
        function_name,
        inspect: Some(Box::new(inspect)),
    };
    rustc_driver::run_compiler(&args, &mut callbacks);
}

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

// No source program is known whose check would take another array without this refusal: the check of
// the element's own array lies in between, and `guarded_array` counts it.
#[test]
fn place_before_stops_at_an_index_assigned_in_between() {
    with_optimized_mir(
        "pub fn test(rows: &[[i32; 2]], mut row: usize) -> usize {
            while rows[row][0] != 0 { row += 1; }
            row
        }",
        "test",
        |tcx, body| {
            let (rows, row) = {
                let mut params = body.args_iter();
                (params.next().unwrap(), params.next().unwrap())
            };
            let array = tcx.mk_place_index(tcx.mk_place_deref(rows.into()), row);
            let blocks = body.basic_blocks.iter_enumerated();
            let locations: Vec<_> = blocks
                .flat_map(|(block, data)| {
                    (0..=data.statements.len()).map(move |statement_index| Location {
                        block,
                        statement_index,
                    })
                })
                .collect();
            let assigns_row = |location: &Location| {
                let statement = body.stmt_at(*location).left();
                let assign = statement.and_then(|statement| statement.kind.as_assign());
                assign.is_some_and(|(place, _)| place.as_local() == Some(row))
            };
            let (assigned, others): (Vec<_>, Vec<_>) = locations.into_iter().partition(assigns_row);
            assert!(!assigned.is_empty());
            assert_eq!(place_before(tcx, &body, &assigned, array), None);
            assert_eq!(place_before(tcx, &body, &others, array), Some(array));
        },
    );
}

/// The array in the variant is not there yet at the check of `a[i]`.
const CHECK_BEFORE_MATCH: &str =
    "pub fn test(a: &[i32; 2], o: &Option<[i32; 2]>, i: usize, c: bool) -> i32 {
        let _ = a[i];
        match o { Some(x) => match x[i] { _ if c => 0, v => v }, None => 0 }
    }";

// What tells the check of `a[i]` from that of `x[i]` is that `x[i]` has one of its own after it. If
// rustc drops that one, since the first has asserted its condition, `guarded_array` needs another way
// to see that the array comes after a test.
#[test]
fn check_before_a_match_does_not_take_the_array_in_the_variant() {
    with_optimized_mir(CHECK_BEFORE_MATCH, "test", |tcx, body| {
        let blocks = body.basic_blocks.indices();
        let checks = blocks.filter(|block| array_check(&body, *block).is_some());
        assert_eq!(checks.count(), 2, "rustc has dropped a repeated check");
        assert_eq!(guarded_arrays(tcx, &body), []);
    });
}

#[test]
fn check_is_counted_whatever_form_its_length_has() {
    with_optimized_mir(CHECK_BEFORE_MATCH, "test", |tcx, mut body| {
        let mut blocks = body.basic_blocks.indices();
        let block = blocks.find(|block| array_check(&body, *block).is_some());
        let terminator = body.basic_blocks.as_mut()[block.unwrap()].terminator_mut();
        let TerminatorKind::Assert { msg, .. } = &mut terminator.kind else {
            unreachable!();
        };
        let AssertMessage::BoundsCheck {
            len: Operand::Constant(len),
            ..
        } = &mut **msg
        else {
            unreachable!();
        };
        let other_form = mir::Const::Ty(tcx.types.usize, ty::Const::from_target_usize(tcx, 2));
        assert_ne!(len.const_, other_form);
        len.const_ = other_form;
        assert_eq!(guarded_arrays(tcx, &body), []);
    });
}
