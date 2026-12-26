//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables -A unreachable-patterns
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The parameter's pattern omits `B`, which has no values in Rust and one in the logic. A run passes no
// `B`, but a formula can name the contract at a ghost one, where `x` is no value of `T`.
use std::convert::Infallible;
use thrust_macros::{context, ensures, law, pre, predicate, requires};
use thrust_models::{Ghost, Model};

trait Good: Model + Sized {
    #[predicate]
    fn good(x: Self) -> bool;

    #[law]
    #[ensures(Self::good(x))]
    fn all_good(x: Self);
}

impl Good for [i64; 2] {
    #[predicate]
    fn good(x: Self) -> bool {
        x.len() == 2
    }

    fn all_good(x: Self) {}
}

enum E<X> {
    A(X),
    B(Infallible),
}

impl<X: Model> Model for E<X> {
    type Ty = E<X::Ty>;
}

#[requires(T::good(x))] //~ ERROR: `match e { E::A(x) => p(x), E::B(_) => true }`
#[ensures(true)]
fn take<T: Good>(E::A(x): E<T>) {}

#[context]
#[requires(true)]
#[ensures(pre!(take::<T>(r)))]
fn first<T: Good>(r: Ghost<E<T::Ty>>, _t: T) {}

fn main() {}
