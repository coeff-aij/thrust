//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

use thrust_macros::{ensures, requires};
#[requires(n >= 0)]
#[ensures(result >= 0)]
fn apply(n: i64, f: impl Fn(i64) -> i64) -> i64 {
    if n >= 0 {
        n
    } else {
        0
    }
}

fn main() {
    assert!(apply(3, |x| x) >= 0);
}
