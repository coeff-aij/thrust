//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

use thrust_macros::{ensures, requires};
#[requires(N == 3)]
#[ensures(result == N)]
fn go<const N: usize>() -> usize { N }

#[requires(M == 3)]
#[ensures(result == M)]
fn outer<const M: usize>() -> usize { go::<M>() }

fn main() { let r = outer::<3>(); assert!(r == 3); }
