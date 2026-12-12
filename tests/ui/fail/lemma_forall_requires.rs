//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// A quantified use gives the lemma's postcondition only where its precondition holds:
// `dbl_mono(a, m)` says nothing of the `m <= a`.

use thrust_models::forall;
use thrust_models::model::UInt;

#[thrust_macros::logic]
#[thrust::opaque]
fn dbl(n: usize) -> usize {
    n + n
}

#[thrust::reveal]
#[thrust_macros::lemma]
#[thrust_macros::requires(a < b)]
#[thrust_macros::ensures(dbl(a) < dbl(b))]
fn dbl_mono(a: usize, b: usize) {}

#[thrust_macros::requires(true)]
#[thrust_macros::ensures(forall(|k: UInt| 0 <= k ==> dbl(a) < dbl(k)))]
fn without_requires(a: usize) {
    thrust_macros::use_lemma!(forall(|m: usize| dbl_mono(a, m)));
}

fn main() {
    without_requires(2);
}
