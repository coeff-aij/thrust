//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// At `([i64; M], [i64; M])` the contract is known only of pairs of arrays that the program has, as no
// formula states their length here: of pairs of any two lengths the contract would be false, and the
// wrong assertion would verify.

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
    let z = 0i64;
    every((a, a));
    assert!(z == 1);
}

fn main() {
    outer([1, 2]);
}
