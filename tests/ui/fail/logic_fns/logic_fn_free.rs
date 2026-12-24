//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

use thrust_macros::{ensures, logic, requires};
#[logic]
fn double(x: i64) -> i64 {
    x * 2
}

#[logic]
fn quad(x: i64) -> i64 {
    double(double(x))
}

#[requires(x >= 0)]
#[ensures(result == double(x) + 1 && quad(x) == 2 * double(x))]
fn double_plus_one(x: i64) -> i64 {
    x + x + 2
}

fn main() {
    assert!(double_plus_one(3) == 7);
}
