//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_macros::{ensures, lemma, logic, requires};
use thrust_models::Model;
// A variant over a generic-typed argument: the obligation is stated at the lemma's type
// parameter and instantiated at each recursive call.
#[logic]
fn rest<T: Model>(_s: &[T], k: i64) -> i64 {
    k
}

#[lemma]
#[thrust_macros::variant(rest::<T>(s, k))]
#[requires(k >= 0)]
#[ensures(k >= 0)]
fn down<T: Model>(s: &[T], k: i64) {
    if k > 0 {
        down(s, k - 1);
    }
}

fn main() {}
