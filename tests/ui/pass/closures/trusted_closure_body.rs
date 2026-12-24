//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A closure in a trusted function is part of its trusted body, so it is not analyzed
// even though it calls a std function that has no specification.

use thrust_macros::{ensures, requires};
#[requires(true)]
#[ensures(result <= 32)]
#[thrust::trusted]
fn bits(x: u32) -> u32 {
    let count = |y: u32| y.trailing_zeros();
    count(x)
}

fn main() {
    assert!(bits(8) <= 32);
}
