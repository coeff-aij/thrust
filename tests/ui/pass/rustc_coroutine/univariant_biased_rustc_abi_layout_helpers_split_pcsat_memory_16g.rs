//@check-pass
//@edition: 2024
//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables -A unused_parens
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=300
//@rustc-env: THRUST_VERIFY_ONLY=rustc_abi::layout::weight_seq_len,rustc_abi::layout::weight_seq_len_of,rustc_abi::layout::weight_seq_nth,rustc_abi::layout::sum_first_push_prefix,rustc_abi::layout::sum_first_push_prefix_all,rustc_abi::layout::weight_seq_sum_nonneg,rustc_abi::layout::weight_total_of_list,rustc_abi::layout::weight_seq_nonneg,rustc_abi::layout::selection_weight_bound,rustc_abi::layout::weight_seq_push_prefix,rustc_abi::layout::weight_total_push,case_study::index_lib::index_count::distinct_all_at_most_once,case_study::index_lib::index_count::occurs,case_study::index_lib::index_weight::weight_at_le,case_study::selection_weights::sel_list_distinct,case_study::selection_weights::sel_list_nth,case_study::index_lib::index_weight::weight_all_below,case_study::index_lib::index_weight::pigeonhole_weight_below,case_study::index_lib::index_weight::weight_below_zero,case_study::index_lib::index_weight::weight_below_succ,case_study::index_lib::index_weight::weight_of_le,case_study::index_lib::index_count::absent
//@rustc-env: THRUST_TRY_SPECS=1 THRUST_SPLIT=1 THRUST_PCSAT_MEMORY=16g
// Generated root: the call graph of `layout()` reaches the functions of row univariant_biased this root selects; see README.md.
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
