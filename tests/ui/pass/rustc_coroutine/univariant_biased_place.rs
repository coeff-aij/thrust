//@ignore-on-host: parked, two goals of its body get no answer; univariant_biased takes it on its contract (see README.md)
//@check-pass
//@edition: 2024
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=300
//@rustc-env: THRUST_VERIFY_ONLY=rustc_abi::layout::LayoutCalculator::univariant_biased_place
//@rustc-env: THRUST_TRY_SPECS=1 THRUST_SPLIT=1 THRUST_CALL_RESULT_DIRECT=1
// Generated root: the call graph of `layout()` reaches `rustc_abi::layout::LayoutCalculator::univariant_biased_place`; see README.md.
// Parked (root-parked.csv): the ui suite does not run this root.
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
