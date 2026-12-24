//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

use thrust_macros::{ensures, logic};
#[logic]
fn swap(x: i64, y: i64) -> (i64, i64) {
    (y, x)
}

#[ensures(result == swap(y, x))]
fn keep(x: i64, y: i64) -> (i64, i64) {
    (y, x)
}

fn main() {
    let (a, b) = keep(1, 2);
    assert!(a == 1 && b == 2);
}
