//@check-pass
//@edition: 2024
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=300
//@rustc-env: THRUST_VERIFY_ONLY=rustc_abi::layout::LayoutCalculator::univariant_biased,case_study::iter::Map::preservation_inv_of_stable_closure,rustc_abi::layout::LayoutCalculator::fields_ok_of_layout_pre,rustc_index::slice::IndexSlice::index,case_study::index_lib::index_count::every_index_occurs,case_study::iter::Map::new,case_study::iter::collect_index_vec,rustc_abi::Niche::available,rustc_abi::Primitive::size,rustc_index::slice::IndexSlice::indices,rustc_index::slice::IndexSlice::len,rustc_index::vec::IndexVec::deref,rustc_index::slice::IndexSlice::from_raw,rustc_index::idx::IdxRange::new,rustc_index::idx::IdxRange::next,rustc_index::slice::IterEnumerated::next,rustc_index::bit_set::BitIter::next,case_study::iter::Map::next,case_study::iter::Filter::next,case_study::iter::Filter::next_at,case_study::iter::Filter::pre_all_step,case_study::index_lib::index_count::index_occurs,case_study::index_lib::index_count::occurs,case_study::index_lib::index_count::occurs_once,case_study::index_lib::index_count::below_at_least,case_study::index_lib::index_count::count_below_succ,case_study::index_lib::index_count::distinct_all_at_most_once,case_study::index_lib::index_count::pigeonhole_count_below,case_study::index_lib::index_count::count_below_zero,case_study::index_lib::index_count::absent,case_study::index_lib::index_count::all_below
//@rustc-env: THRUST_TRY_SPECS=1 THRUST_SPLIT=1 THRUST_CALL_RESULT_DIRECT=1
// Generated root: the call graph of `layout()` reaches `rustc_abi::layout::LayoutCalculator::univariant_biased`; see README.md.
#![feature(new_range_api)]

#[path = "../../../rustc_coroutine/compiler/rustc_hashes/src/lib.rs"]
pub mod rustc_hashes;
#[path = "../../../rustc_coroutine/compiler/rustc_index/src/lib.rs"]
pub mod rustc_index;
#[path = "../../../rustc_coroutine/compiler/rustc_abi/src/lib.rs"]
pub mod rustc_abi;
#[path = "../../../rustc_coroutine/thrust/mod.rs"]
pub mod case_study;

fn main() {}
