//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The last arm binds the payload of `A`: the value of the `match` is that payload, not `*d`.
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

// each variant has an arm
#[requires(true)]
#[ensures(result == (match r { E::B(_) => *d, E::A(x) => x }))]
fn all_arms<T: Model + Copy>(r: E<T>, d: &T) -> T {
    match r {
        E::B(_) => *d,
        E::A(x) => x,
    }
}

fn main() {
    assert!(all_arms(E::A(3i64), &4) == 4);
}
