//@error-in-other-file: Unsat
//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off --cfg thrust_selection_weights_fail
//@no-rustfix
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=300 THRUST_TRY_SPECS=1
//@rustc-env: THRUST_VERIFY_ONLY=case_study::selection_weights::sel_list_nth_off_by_one,case_study::selection_weights::sel_list_distinct_duplicate_local
//@rustc-env: THRUST_SPLIT=1 THRUST_SPLIT_GOALS=1
// The fail twin of selection_weights.rs (`cfg(thrust_selection_weights_fail)`): `sel_list_nth` with a length one too large, and
// `sel_list_distinct` with a local twice in the selected class. The code is the module tree under tests/rustc_coroutine/.
#![allow(unexpected_cfgs)]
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
