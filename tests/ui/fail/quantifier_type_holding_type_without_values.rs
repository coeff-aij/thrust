//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=z3

// `Err` has no values in Rust and one in the logic, `Err(())`. It is found through the field of an
// enum and the reference in it.
use std::convert::Infallible;
use thrust_models::{exists, Model};

enum E<'a> {
    A(i64),
    B(&'a Result<i64, Infallible>),
}

impl Model for E<'_> {
    type Ty = Self;
}

fn main() {
    thrust_macros::proof_assert!(exists(|e: E<'_>| matches!(e, E::B(Err(_))))); //~ ERROR: a quantifier cannot bind
}
