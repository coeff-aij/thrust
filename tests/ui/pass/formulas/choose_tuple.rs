//@check-pass
//@compile-flags: -Adead_code -A unused-variables -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

use thrust_macros::{choose, ensures, predicate, proof_assert, requires};
use thrust_models::exists;
use thrust_models::Ghost;

#[predicate]
fn halves(n: i64) -> bool {
    exists(|a: i64, b: i64| n == 2 * a && b == a + 1)
}

// `choose!` of an `exists` that binds two variables names a tuple of witnesses: `p.0` and `p.1`
// satisfy the body from then on.

#[requires(halves(n) && 0 <= n && n <= 1000)]
#[ensures(true)]
fn half(n: i64) {
    let p = choose!(|n: i64| -> (i64, i64) { halves(n) });
    proof_assert!(|n: i64, p: Ghost<(i64, i64)>| n == 2 * p.0 && p.1 == p.0 + 1);
}

fn main() {
    half(4);
}
