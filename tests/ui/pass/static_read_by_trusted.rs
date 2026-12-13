//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A trusted body reads a static; the ignored check does not follow static initializers.

use thrust_macros::{ensures, requires};
static X: i32 = 5;

#[thrust::trusted]
#[requires(true)]
#[ensures(result == 5)]
fn t() -> i32 {
    X
}

fn main() {
    assert!(t() == 5);
}
