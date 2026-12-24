//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
#![allow(thrust::repeated_formula, reason = "the repeated formulas are not named by predicates yet: a predicate changes the emitted clauses, so naming them is left to a change checked with the solver")]

use thrust_macros::{ensures, requires};
use thrust_models::model::Seq;

#[requires(true)]
#[ensures(
    result.len() == Seq::empty().push(10).push(20).push(30).len()
    && result[0] == Seq::empty().push(10).push(20).push(30)[0]
    && result[1] == Seq::empty().push(10).push(20).push(30)[1]
    && result[2] == Seq::empty().push(10).push(20).push(30)[2]
)]
fn build_three() -> Vec<i64> {
    let mut v = Vec::new();
    v.push(10);
    v.push(20);
    v.push(30);
    v
}

fn main() {
    let v = build_three();
    assert!(v.len() == 3);
    assert!(v[0] == 10);
    assert!(v[1] == 20);
    assert!(v[2] == 30);
}
