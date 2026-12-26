//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `every`, `every_some` and `every_first` are proved for a type parameter from its law. At `usize` their
// `forall`s are known of the values `>= 0`, in the payload and in the elements too, of which the law of
// `usize` holds.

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
#[ensures(forall(|x: T::Ty| T::good(x)))]
fn every<T: Good>(_: T) {}

#[context]
#[requires(true)]
#[ensures(forall(|o: Option<T::Ty>, x: T::Ty| o == Some(x) ==> T::good(x)))]
fn every_some<T: Good>(_: T) {}

#[context]
#[requires(true)]
#[ensures(forall(|a: Array<Int, T::Ty>| T::good(a[0])))]
fn every_first<T: Good>(_: T) {}

#[requires(true)]
#[ensures(usize::good(n))]
fn at_value(n: usize) {
    every(n);
}

#[requires(true)]
#[ensures(usize::good(n))]
fn at_payload(n: usize) {
    every_some(n);
}

fn main() {
    at_value(3);
    at_payload(3);
    every_first(3usize);
}
