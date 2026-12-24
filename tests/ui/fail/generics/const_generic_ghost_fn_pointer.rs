//@error-in-other-file: takes its const generic parameters as implicit arguments
//@compile-flags: -C debug-assertions=off

use thrust_macros::{ensures, requires};
#[requires(N == 3)]
#[ensures(result == N)]
fn go<const N: usize>() -> usize { N }
fn main() { let p: fn() -> usize = go::<5>; let r = p(); assert!(r == 4); }
