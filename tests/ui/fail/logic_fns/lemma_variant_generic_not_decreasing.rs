//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_macros::{ensures, lemma, logic, requires};
use thrust_models::Model;
// The variant over a generic-typed argument is checked: `k + 1` does not decrease it.
#[logic]
fn rest<T: Model>(_s: &[T], k: i64) -> i64 {
    k
}

#[lemma]
#[thrust_macros::variant(rest::<T>(s, k))]
#[requires(k >= 0)]
#[ensures(false)]
fn up<T: Model>(s: &[T], k: i64) {
    up(s, k + 1);
}

fn main() {}
