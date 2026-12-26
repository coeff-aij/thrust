//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The variant that rustc lets a `match` omit has an arm, where the formula is true. Without it the
// formula is false at a value of that variant, which the proof does not know that no run has.
use std::convert::Infallible;
use thrust_macros::{ensures, law, predicate, proof_assert, requires};
use thrust_models::Model;

trait Good: Model + Sized {
    #[predicate]
    fn good(x: Self) -> bool;

    #[law]
    #[ensures(Self::good(x))]
    fn all_good(x: Self);
}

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

#[requires(true)]
#[ensures(match r { E::A(x) => T::good(x), E::B(_) => true })]
fn payload_is_good<T: Good>(r: E<T>) {}

#[requires(true)]
#[ensures(true)]
fn payload_is_good_here<T: Good>(r: E<T>) {
    proof_assert!(|r: E<T>| match r { E::A(x) => T::good(x), E::B(_) => true });
}

fn main() {
    let E::A(n) = id(E::A(3i64));
    assert!(n == 3);
}
