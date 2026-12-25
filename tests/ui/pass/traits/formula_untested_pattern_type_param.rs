//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A pattern that is taken without a test, the last arm's or a parameter's, may bind a variable of a
// type parameter's type where the formula does not read it from an omitted variant.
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

enum One<X> {
    A(X, Option<Infallible>),
}

impl<X: Model> Model for One<X> {
    type Ty = One<X::Ty>;
}

// there is one variant
#[requires(true)]
#[ensures(result == (match r { One::A(x, _) => x }))]
fn one_variant<T: Model>(r: One<T>) -> T {
    let One::A(x, _) = r;
    x
}

// the contract does not use `x`
#[requires(true)]
#[ensures(true)]
fn unused<T: Model>(E::A(x): E<T>) -> T {
    x
}

// `y` is not read from the enum
#[requires(true)]
#[ensures(result == y)]
fn sibling<T: Model>((E::A(x), y): (E<T>, T)) -> T {
    y
}

fn main() {
    assert!(all_arms(E::A(3i64), &4) == 3);
    assert!(one_variant(One::A(3i64, None)) == 3);
    unused(E::A(3i64));
    assert!(sibling((E::A(3i64), 4i64)) == 4);
}
