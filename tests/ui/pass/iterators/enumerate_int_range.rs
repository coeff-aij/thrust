//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_CHECK_OVERFLOW=conversions THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=120

// Under `THRUST_CHECK_OVERFLOW`, `enumerate` requires that the iterator produce at most `usize::MAX`
// items, which a slice iterator does: its count stays below the length.

use thrust_macros::{ensures, requires};
#[requires(true)]
#[ensures(true)]
fn f(v: &Vec<i64>) {
    for (i, x) in v.iter().enumerate() {
        assert!(i < v.len());
        let _ = x;
    }
}

fn main() {}
