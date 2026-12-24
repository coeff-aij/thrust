//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

use thrust_macros::{ensures, requires};
fn go<const A: usize, const B: usize>() -> usize { A + B }
#[thrust::extern_spec_fn]
#[requires(A <= 100)]
#[ensures(result == A + 3)]
fn _extern_spec_go<const A: usize>() -> usize { go::<A, 3>() }
fn main() { let r = go::<1, 5>(); assert!(r == 4); }
