//@error-in-other-file: Unsat
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `e == E::Empty` tells the variants apart also where the other one holds a value without a model.

use thrust_macros::{ensures, requires};
use thrust_models::Model;

enum E<T> {
    Empty,
    Holds(T),
}

impl<T> Model for E<T> {
    type Ty = E<T>;
}

#[requires(e == E::Empty)]
#[ensures(true)]
fn only_empty<T>(e: E<T>) {}

fn main() {
    only_empty(E::Holds("a"));
}
