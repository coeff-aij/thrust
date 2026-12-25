//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=z3

// The logic has a value of every type, `()` for `Infallible`, so this formula, true in Rust, would be
// false in the query, and assuming it would prove the assertion.
use std::convert::Infallible;
use thrust_models::forall;

fn f(x: i64) {
    thrust_macros::assume!(|x: i64| x == 0 && forall(|i: Infallible| false)); //~ ERROR: a quantifier cannot bind
    assert!(x == 1);
}

fn main() {
    f(0);
}
