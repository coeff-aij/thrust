//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The element of a sequence of `T::Ty` is taken for a value of `T` in a generic function, and is no
// `[i64; 2]` at the instance: the elements of a `Ghost<Seq<Seq<Int>>>` have any length.

use thrust_macros::{context, ensures, ghost, law, predicate, requires};
use thrust_models::{
    model::{Int, Seq},
    Ghost, Model,
};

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

#[context]
#[requires(true)]
#[ensures(T::good(s))]
fn every<T: Good>(s: Ghost<T>) {}

#[context]
#[requires(x.len() == 1)]
#[ensures(result == x[0])]
fn first<T: Model>(x: Ghost<Seq<<T as Model>::Ty>>) -> Ghost<T> {
    ghost!(|x: Ghost<Seq<<T as Model>::Ty>>| -> T { x[0] })
}

fn main() {
    let z = 0i64;
    let x: Ghost<Seq<Seq<Int>>> = ghost!(|z: i64| -> Seq<Seq<Int>> {
        Seq::singleton(Seq::singleton(z))
    });
    every::<[i64; 2]>(first::<[i64; 2]>(x));
    assert!(z == 1);
}
