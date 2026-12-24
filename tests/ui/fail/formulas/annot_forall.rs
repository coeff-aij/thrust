//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

use thrust_macros::{ensures, requires};
use thrust_models::forall;

#[requires(true)]
#[ensures(result > x && forall(|y: i32| y <= x || result < y))]
fn succ(x: i32) -> i32 {
    x + 1
}

fn main() {}
