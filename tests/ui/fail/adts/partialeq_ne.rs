//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
use thrust_macros::{ensures, requires};
use thrust_models::Model;
#[derive(PartialEq)]
enum E {
    A(i64),
    B,
}

impl Model for E {
    type Ty = E;
}

#[requires(x == E::A(1) && y == E::A(1))]
#[ensures(true)]
fn check(x: E, y: E) {
    assert!(x != y);
}

fn main() {
    check(E::A(1), E::A(1));
}
