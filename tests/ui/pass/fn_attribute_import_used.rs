//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// `ensures` and `requires` are imported, and used only as the attributes of a function: neither
// import is reported as unused.
#![deny(unused_imports)]
use thrust_macros::{ensures, requires};

#[requires(true)]
#[ensures(result == x)]
fn id(x: i64) -> i64 {
    x
}

fn main() {
    assert!(id(4) == 4);
}
