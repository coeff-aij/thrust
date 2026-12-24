//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_CHECK_OVERFLOW=conversions THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_VERIFY_ONLY=main_with
// With `THRUST_CHECK_OVERFLOW`, an opaque logic function keeps only the range of its result type, `u8`:
// `widen(a) < 255` does not follow from it.

use counts::widen;
use thrust_macros::{ensures, requires};
mod counts {
    use thrust_macros::logic;
    #[logic]
    #[thrust::opaque]
    pub fn widen(a: u8) -> u8 {
        a
    }
}

#[requires(true)]
#[ensures(widen(a) < 255)]
fn main_with(a: u8) {}

fn main() {
    main_with(3);
}
