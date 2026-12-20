//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=300
//@rustc-env: THRUST_VERIFY_ONLY=case_study::index_lib::index_weight::weight_below_succ,case_study::index_lib::index_weight::weight_of_le,case_study::index_lib::index_weight::weight_below_zero,case_study::index_lib::index_weight::pigeonhole_weight_below,case_study::index_lib::index_weight::weight_all_below,case_study::index_lib::index_weight::weight_at_le,case_study::index_lib::index_weight::weight_at_nonneg,case_study::index_lib::index_weight::weight_at_le_distinct,case_study::index_lib::index_count::distinct_all_at_most_once,case_study::index_lib::index_count::absent
//@rustc-env: THRUST_TRY_SPECS=1 THRUST_SPLIT=1 THRUST_SPLIT_GOALS=1
// Generated root: the call graph of `layout()` reaches the functions of row standins this root selects; see README.md.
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
