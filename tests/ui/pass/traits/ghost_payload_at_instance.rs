//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A ghost value has all the facts of its type, those of an enum's payload too: a contract that was
// proved for a value of `T` is assumed of it.

use thrust_macros::{context, ensures, ghost, law, predicate, requires};
use thrust_models::{forall, Ghost, Model};

trait Good: Model + Sized {
    #[predicate]
    fn good(x: Self) -> bool;

    #[law]
    #[ensures(Self::good(x))]
    fn all_good(x: Self);
}

impl Good for usize {
    #[predicate]
    fn good(x: Self) -> bool {
        x >= 0
    }

    fn all_good(x: Self) {}
}

#[context]
#[requires(true)]
#[ensures(forall(|y: T::Ty| x == Some(y) ==> T::good(y)))]
fn every<T: Good>(x: Ghost<Option<T>>) {}

#[requires(z >= 1)]
#[ensures(true)]
fn below(z: usize) {
    let g: Ghost<Option<usize>> = ghost!(|z: usize| -> Option<usize> { Some(z - 1) });
    every::<usize>(g);
}

fn main() {}
