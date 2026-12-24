//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_macros::{ensures, requires};
#[requires(true)]
#[ensures(result == x)]
fn id<T>(x: i32, _t: T) -> i32 {
    x + 1
}

fn main() {
    let _ = id(0, true);
}
