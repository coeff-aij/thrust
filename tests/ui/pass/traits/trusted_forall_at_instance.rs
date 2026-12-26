//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A variable over `T::Ty` ranges in a trusted contract, as in a predicate, over the values of the type
// that stands for `T`: at `[i64; 2]`, sequences of length 2.

use thrust_macros::{context, ensures, predicate, requires};
use thrust_models::{exists, forall, Model};

trait Good: Model + Sized {
    #[predicate]
    fn good(x: Self) -> bool;
}

impl Good for [i64; 2] {
    #[predicate]
    fn good(x: Self) -> bool {
        x.len() == 2
    }
}

#[context]
#[predicate]
fn every_good<T: Good>(_y: T) -> bool {
    forall(|x: <T as Model>::Ty| T::good(x))
}

#[thrust::trusted]
#[context]
#[requires(every_good::<T>(t))]
#[ensures(forall(|x: T::Ty| T::good(x)))]
fn every<T: Good>(t: T) {}

#[thrust::trusted]
#[context]
#[requires(forall(|x: T::Ty| T::good(x)))]
#[ensures(every_good::<T>(t))]
fn every_by_predicate<T: Good>(t: T) {}

#[thrust::trusted]
#[context]
#[requires(true)]
#[ensures(exists(|x: T::Ty| result == Some(x)))]
fn wrap<T: Model>(x: T) -> Option<T> {
    Some(x)
}

#[requires(true)]
#[ensures(true)]
fn f(a: [i64; 2]) {
    every(a);
    every_by_predicate(a);
    assert!(wrap(a).is_some());
}

fn main() {}
