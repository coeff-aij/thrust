//@check-pass
//@compile-flags: -C debug-assertions=off

// `i32::MIN.abs()` overflows: it panics with overflow checks and returns `i32::MIN` without them,
// so `abs` requires its argument above `i32::MIN`.

use thrust_macros::{ensures, requires};
#[requires(x > i32::MIN)]
#[ensures(true)]
fn f(x: i32) {
    assert!(x.abs() >= 0);
}

fn main() {
    f(-3);
}
