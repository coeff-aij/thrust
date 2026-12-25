//@check-pass
//@compile-flags: -Adead_code -Aunused_variables -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The length of an array of the type `[i64; N]` is that of every other one, whatever `N` is.

use thrust_macros::{ensures, requires};
use thrust_models::Ghost;

#[requires(true)]
#[ensures(true)]
fn pass_on<const N: usize, const M: usize>(a: [i64; N], b: [i64; M]) {
    let pair: Ghost<([i64; N], [i64; M])> = thrust_macros::ghost!(|
        a: [i64; N],
        b: [i64; M]
    | -> ([i64; N], [i64; M]) { (a, b) });
}

fn main() {}
