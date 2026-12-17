//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=300
//@rustc-env: THRUST_VERIFY_ONLY=case_study::index_lib::index_count::l3,case_study::index_lib::index_count::absent,case_study::index_lib::index_count::l4_all,case_study::index_lib::index_count::l0,case_study::index_lib::index_count::l5,case_study::index_lib::index_count::l6,case_study::index_lib::index_count::permutation_split,case_study::index_lib::index_count::all_below,case_study::index_lib::index_count::below_at_least,case_study::index_lib::index_count::occurs,case_study::index_lib::index_count::occurs_once,case_study::index_lib::index_count::index_occurs,case_study::index_lib::index_count::every_index_occurs,case_study::index_lib::index_count::inverse_permutation
//@rustc-env: THRUST_TRY_SPECS=1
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
