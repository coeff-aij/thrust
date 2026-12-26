//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `every_first` is proved for a type parameter from its law. At `usize` its `forall` ranges over the
// arrays whose elements are `>= 0` only, as the law does: over every array it would be false.

use thrust_macros::{context, ensures, law, predicate, requires};
use thrust_models::model::{Array, Int};
use thrust_models::{forall, Model};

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
#[ensures(forall(|a: Array<Int, T::Ty>| T::good(a[0])))]
fn every_first<T: Good>(_: T) {}

fn main() {
    every_first(3usize);
    let zero = 0i64;
    assert!(zero == 1);
}
