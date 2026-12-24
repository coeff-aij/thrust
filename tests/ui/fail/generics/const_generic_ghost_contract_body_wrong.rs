//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

use thrust_macros::{ensures, requires};
#[requires(N == 3)]
#[ensures(result == N + 1)]
fn go<const N: usize>() -> usize { N }
fn main() { let r = go::<3>(); assert!(r == 4); }
