//@compile-flags: -Adead_code -C debug-assertions=off

// At `([i64; M], [i64; M])` the variable of the contract ranges over pairs of arrays of one length, and
// a formula of `outer`'s caller knows no `M`: as written it would speak of pairs of any two lengths.

use thrust_macros::{context, ensures, predicate, requires};
use thrust_models::{forall, Model};

trait Good: Model + Sized {
    #[predicate]
    fn good(x: Self) -> bool;
}

impl<const N: usize> Good for ([i64; N], [i64; N]) {
    #[predicate]
    fn good(x: Self) -> bool {
        x.0.len() == x.1.len()
    }
}

#[thrust::trusted]
#[context]
#[requires(true)]
#[ensures(forall(|x: T::Ty| T::good(x)))]
fn every<T: Good>(_: T) {}

#[requires(true)]
#[ensures(true)]
fn outer<const M: usize>(a: [i64; M]) {
    //~^ ERROR: at types where it cannot be stated: the length `M` of an array
    every((a, a));
}

fn main() {
    outer([1, 2]);
}
