//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_VERIFY_ONLY=main_with
// `gap` is `#[thrust::opaque]` and no function that reveals it is analyzed here, but its value
// keeps the fact of its result type, `usize`: `gap(a, b) >= 0` holds without its definition.

use counts::gap;
use thrust_macros::{ensures, requires};
mod counts {
    use thrust_macros::logic;
    #[logic]
    #[thrust::opaque]
    pub fn gap(a: usize, b: usize) -> usize {
        if a >= b { a - b } else { 0 }
    }
}

#[requires(true)]
#[ensures(gap(a, b) >= 0)]
fn main_with(a: usize, b: usize) {}

fn main() {
    main_with(3, 5);
}
