//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The payload that the contract gives back at `A` is the one passed.
use std::convert::Infallible;
use thrust_macros::{ensures, requires};
use thrust_models::Model;

enum E<X> {
    A(X),
    B(Infallible),
}

impl<X: Model> Model for E<X> {
    type Ty = E<X::Ty>;
}

#[requires(true)]
#[ensures(match r { E::A(x) => result == E::A(x), E::B(_) => true })]
fn id<T: Model>(r: E<T>) -> E<T> {
    r
}

fn main() {
    let E::A(n) = id(E::A(3i64));
    assert!(n == 4);
}
