//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

use thrust_macros::{ensures, requires};

#[requires(a <= b)]
#[ensures(a + result == b)]
fn gap(a: u64, b: u64) -> u64 {
    a.abs_diff(b)
}

fn main() {
    assert!(gap(7, 10) == 3);
    assert!(10usize.abs_diff(7) == 3);
    // The distance of two signed values may exceed their type.
    assert!(i8::MIN.abs_diff(i8::MAX) == 127);
    assert!((-3i128).abs_diff(4) == 7);
}
