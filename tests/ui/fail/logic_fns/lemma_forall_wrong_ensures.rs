//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// A lemma used at every value is still verified: its wrong postcondition is rejected in its body.

use thrust_macros::{ensures, lemma, logic, requires};
use thrust_models::forall;
use thrust_models::model::UInt;

#[logic]
#[thrust::opaque]
fn dbl(n: usize) -> usize {
    n + n
}

#[thrust::reveal]
#[lemma]
#[requires(true)]
#[ensures(dbl(n) < n)]
fn dbl_lt(n: usize) {}

#[requires(true)]
#[ensures(forall(|k: UInt| 0 <= k ==> dbl(k) < k))]
fn uses_wrong() {
    thrust_macros::use_lemma!(forall(|m: usize| dbl_lt(m)));
}

fn main() {
    uses_wrong();
}
