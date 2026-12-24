//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

use thrust_macros::{ensures, requires};
fn go<const A: usize, const B: usize>() -> usize { B }
#[thrust::extern_spec_fn]
#[requires(true)]
#[ensures(result == A)]
fn _extern_spec_go<const B: usize, const A: usize>() -> usize { go::<A, B>() }
fn main() { let r = go::<1, 2>(); assert!(r == 2); }
