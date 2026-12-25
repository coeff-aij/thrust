//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables -A unreachable-patterns
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `first` proves `T::good` of a part of the payload of `A` by the law, for every value of `r`. At
// `E::B`, which only the logic has, it says nothing of a payload: one there would be a sequence of
// length 2 for one call and of length 3 for the other.
use std::convert::Infallible;
use thrust_macros::{context, ensures, law, predicate, requires};
use thrust_models::model::{Int, Seq};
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

impl Good for [i64; 3] {
    #[predicate]
    fn good(x: Self) -> bool {
        x.len() == 3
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
#[ensures(match r { E::A(p) => T::good(p.0) })]
fn first<T: Good>(r: Ghost<E<T::Ty>>, _t: T) {}

#[requires(!matches!(r, E::A(_)))]
fn at_both_lengths(r: Ghost<E<Seq<Int>>>, z: i64) {
    first(r, [z, z]);
    first(r, [z, z, z]);
    assert!(z == 1);
}

fn main() {}
