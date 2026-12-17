//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A spec of a target with ghost consts that fixes one of them, for a target with a late-bound
// lifetime: the target's parameters are bound without a panic.
use thrust_macros::{ensures, requires};
fn go<'a, const A: usize, const B: usize>(x: &'a usize) -> usize { A + B + *x }
#[thrust::extern_spec_fn]
#[requires(A <= 100)]
#[ensures(result == A + 3 + *x)]
fn _extern_spec_go<'a, const A: usize>(x: &'a usize) -> usize { go::<A, 3>(x) }
fn main() { let r = go::<1, 3>(&2); assert!(r == 6); }
