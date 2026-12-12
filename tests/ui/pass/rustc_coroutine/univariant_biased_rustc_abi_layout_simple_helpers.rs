//@check-pass
//@edition: 2024
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=300
//@rustc-env: THRUST_VERIFY_ONLY=rustc_abi::layout::simple::LayoutData::scalar_pair,rustc_abi::Niche::available,rustc_abi::Niche::from_scalar,rustc_abi::Scalar::align,rustc_abi::Scalar::size,rustc_abi::Primitive::size,rustc_abi::Primitive::align
//@rustc-env: THRUST_TRY_SPECS=1 THRUST_SPLIT=1 THRUST_SPLIT_GOALS=1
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
