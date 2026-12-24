//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

use thrust_macros::{ensures, requires};
#[requires(x == 5)]
#[ensures(true)]
fn go<const N: usize>(x: i64) { let m: usize = N; assert!(m >= 1); }
fn main() { go::<0>(5); }
