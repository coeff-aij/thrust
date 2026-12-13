//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

use thrust_macros::{ensures, predicate, requires};
#[predicate]
fn is_double(x: i64, doubled_x: i64) -> bool {
    x * 2 == doubled_x
}

#[requires(true)]
#[ensures(is_double(x, result))]
fn double(x: i64) -> i64 {
    x + x + x
}

fn main() {
    let a = 3;
    assert!(double(a) == 9);
}
