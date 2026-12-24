//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

// In an `ensures`, a `mut` parameter denotes its value at the call, not the one the body leaves.

use thrust_macros::{ensures, requires};
#[requires(n >= 0)]
#[ensures(result == 2 * n + 1)]
fn double(mut n: i64) -> i64 {
    let mut r = 0;
    while n > 0 {
        r += 2;
        n -= 1;
    }
    r
}

fn main() {}
