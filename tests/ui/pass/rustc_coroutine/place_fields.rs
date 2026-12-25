//@check-pass
//@edition: 2024
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=300
//@rustc-env: THRUST_VERIFY_ONLY=rustc_abi::layout::LayoutCalculator::place_fields,rustc_abi::layout::LayoutCalculator::weight_at_le_of_order_ok,rustc_index::slice::IndexSlice::len,rustc_abi::LayoutData::is_unsized,rustc_index::vec::IndexVec::deref,rustc_abi::layout::LayoutCalculator::field_weight_is,rustc_abi::layout::LayoutCalculator::field_wf_of_fields_ok,rustc_abi::layout::LayoutCalculator::weights_nonneg,rustc_abi::layout::LayoutCalculator::end_niche_of_placed,rustc_abi::layout::LayoutCalculator::none_misplaced_of_placed,rustc_index::vec::{impl}::into_iter,rustc_index::slice::IndexSlice::index,rustc_abi::layout::LayoutCalculator::place_field,rustc_index::slice::IndexSlice::index_mut,rustc_index::vec::IndexVec::deref_mut,rustc_abi::Size::checked_add,rustc_abi::layout::LayoutCalculator::offer_niche,rustc_abi::Niche::available,rustc_abi::Primitive::size,rustc_abi::Size::from_bytes,rustc_index::slice::IndexSlice::from_raw_mut,rustc_abi::layout::weight_seq_nth,rustc_abi::layout::weight_seq_len,rustc_index::slice::IndexSlice::from_raw,case_study::index_lib::index_weight::weight_at_le_distinct,case_study::index_lib::index_count::distinct_all_at_most_once,case_study::index_lib::index_weight::weight_at_le,case_study::index_lib::index_weight::weight_all_below,case_study::index_lib::index_weight::pigeonhole_weight_below,case_study::index_lib::index_weight::weight_below_zero,case_study::index_lib::index_weight::weight_below_succ,case_study::index_lib::index_weight::weight_of_le,case_study::index_lib::index_count::absent,rustc_index::slice::IndexSlice::iter_mut
//@rustc-env: THRUST_TRY_SPECS=1 THRUST_SPLIT=1 THRUST_SPLIT_GOALS=1
// Generated root: the call graph of `layout()` reaches `rustc_abi::layout::LayoutCalculator::place_fields`; see README.md.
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
