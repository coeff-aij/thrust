//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=300
//@rustc-env: THRUST_VERIFY_ONLY=rustc_index::slice::IndexSlice::from_raw,rustc_index::slice::IndexSlice::from_raw_mut,rustc_index::slice::IndexSlice::len,rustc_index::slice::IndexSlice::next_index,rustc_index::slice::IndexSlice::iter,rustc_index::slice::IndexSlice::iter_enumerated,rustc_index::slice::IndexSlice::indices,rustc_index::slice::IndexSlice::iter_mut,rustc_index::slice::IndexSlice::invert_bijective_mapping,rustc_index::slice::IndexSlice::index,rustc_index::slice::IndexSlice::index_mut,rustc_index::slice::_extern_spec_index_slice_index,rustc_index::slice::_extern_spec_index_slice_index_mut,rustc_index::slice::IterEnumerated::next,rustc_index::vec::IndexVec::deref,rustc_index::vec::IndexVec::deref_mut,case_study::index_lib::index_count::inverse_permutation,case_study::index_lib::index_sum::permutation_sum,case_study::index_lib::index_sum::index_sum_all_below,case_study::index_lib::index_sum::permutation_sum_below,case_study::index_lib::index_count::occurs_once,case_study::index_lib::index_sum::index_sum_below_zero,case_study::index_lib::index_sum::index_sum_below_succ,case_study::index_lib::index_sum::index_sum_of_once,case_study::index_lib::index_count::below_at_least,case_study::index_lib::index_count::count_below_succ,case_study::index_lib::index_count::distinct_all_at_most_once,case_study::index_lib::index_count::pigeonhole_count_below,case_study::index_lib::index_count::count_below_zero,case_study::index_lib::index_count::absent,case_study::index_lib::index_count::all_below,case_study::index_lib::index_count::every_index_occurs,case_study::index_lib::index_count::index_occurs,case_study::index_lib::index_count::occurs,rustc_index::idx::IdxRange::new
//@rustc-env: THRUST_TRY_SPECS=1 THRUST_SPLIT=1 THRUST_SPLIT_GOALS=1
// Generated root: the call graph of `layout()` reaches the functions of row rustc_index this root selects; see README.md.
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
