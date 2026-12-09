//@no-rustfix
//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=300
//@rustc-env: THRUST_VERIFY_ONLY=rustc_abi::ReprOptions,main
// The derived `ReprOptions::default` against the extern spec `_extern_spec_repr_options_default`
// in rustc_abi's lib.rs: `ReprOptions` has no `repr` alignment and no `pack`, which `layout()`
// reads. Selecting `ReprOptions` makes Thrust check the derived body against that spec, which it
// builds through `Option`'s `default`, and `main` reads the contract.
// The code is the module tree under tests/rustc_coroutine/; this file selects the stage and
// drives it.
#![feature(new_range_api)]

#[path = "../../../rustc_coroutine/compiler/rustc_hashes/src/lib.rs"]
pub mod rustc_hashes;
#[path = "../../../rustc_coroutine/compiler/rustc_index/src/lib.rs"]
pub mod rustc_index;
#[path = "../../../rustc_coroutine/compiler/rustc_abi/src/lib.rs"]
pub mod rustc_abi;
#[path = "../../../rustc_coroutine/thrust/mod.rs"]
pub mod case_study;

use rustc_abi::*;

// The fail twin asserts what the contract refutes: `align` is `None`.
fn main() {
    let r = ReprOptions::default();
    assert!(r.align.is_some());
}
