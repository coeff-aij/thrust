//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=z3

// `Void` has a value in the logic, for which such a `match` says nothing.
use thrust_models::Model;

enum Void {}

impl Model for Void {
    type Ty = Self;
}

#[thrust_macros::predicate]
fn absurd(v: Void) -> bool {
    match v {} //~ ERROR: a `match` without arms
}

#[thrust_macros::requires(absurd(v))]
fn f(v: Void) {}

fn main() {}
