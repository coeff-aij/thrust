//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off --cfg thrust_invert_after_loop_fail
//@no-rustfix
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=300 THRUST_TRY_SPECS=1
//@rustc-env: THRUST_VERIFY_ONLY=rustc_index::slice::IndexSlice::invert_bijective_mapping
//@rustc-env: THRUST_SPLIT=1 THRUST_SPLIT_GOALS=1
// Twin of `IndexSlice::invert_bijective_mapping`'s loop, which the index.rs pass root verifies:
// `cfg(thrust_invert_after_loop_fail)` asserts after the loop that the inverse is empty, false for
// a non-empty `self`. A run that refutes it goes through the loop at least once and reaches the
// second assertion's point, which the twins of invert_assert.rs do not show: their second
// assertion is already false for an empty `self`. The code is the module tree under
// tests/rustc_coroutine/; this file selects only `invert_bijective_mapping`.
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
