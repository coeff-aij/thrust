//@no-rustfix
//@error-in-other-file: is `#[thrust::ignored]`, so a call of it has no checked type
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_VERIFY_ONLY=main
// The case study leaves its hand-written `Debug::fmt` impls `#[thrust::ignored]` (see the README
// of the pass roots). Thrust refuses a verified function that can run one: `Result::unwrap`
// prints its error with `Debug::fmt`, so unwrapping a `Result<_, Size>` reaches `Size`'s. The pass
// roots compile, so none of their verified functions reaches an ignored `fmt`.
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

fn main() {
    let r: Result<u32, Size> = Ok(1);
    let _ = r.unwrap();
}
