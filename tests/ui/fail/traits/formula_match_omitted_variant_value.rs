//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables -A unreachable-patterns
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The value of the `match` at `E::B`, which only the logic has, would have to be one of `T`, which an
// instance does not tell apart from others of its sort.
use std::convert::Infallible;
use thrust_macros::{context, ensures, law, predicate, requires};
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
    A((X, X)),
    B(Infallible),
}

impl<X> Model for E<X> {
    type Ty = Self;
}

#[context]
#[requires(true)]
#[ensures(T::good(match r { E::A(p) => p.0 }))] //~ ERROR: may omit a variant without values
fn first<T: Good>(r: Ghost<E<T::Ty>>, _t: T) {}

fn main() {}
