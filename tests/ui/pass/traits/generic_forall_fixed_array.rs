//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// At `[i64; 2]` a `forall` over the model `T::Ty` is known of the models of arrays, sequences of length
// 2, and an `exists` is proved by one.

use thrust_macros::{context, ensures, law, predicate, requires};
use thrust_models::{exists, forall, Model};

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
#[ensures(forall(|x: T::Ty| T::good(x)))]
fn every<T: Good>(_t: T) {}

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
    assert!(wrap(a).is_some());
}

fn main() {}
