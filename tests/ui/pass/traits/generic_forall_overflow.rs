//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_CHECK_OVERFLOW=conversions THRUST_SOLVER=tests/thrust-pcsat-wrapper

// With `THRUST_CHECK_OVERFLOW` a variable over a type parameter's model has the length of the array and
// the range of its elements, in an enum's payload too.

use thrust_macros::{context, ensures, law, predicate, requires};
use thrust_models::{forall, Model};

trait Good: Model + Sized {
    #[predicate]
    fn good(x: Self) -> bool;

    #[law]
    #[ensures(Self::good(x))]
    fn all_good(x: Self);
}

impl Good for [u8; 2] {
    #[predicate]
    fn good(x: Self) -> bool {
        x.len() == 2 && x[0] <= 255
    }

    fn all_good(x: Self) {}
}

#[context]
#[requires(true)]
#[ensures(forall(|x: Option<T::Ty>, y: T::Ty| x == Some(y) ==> T::good(y)))]
fn every<T: Good>(_t: T) {}

#[requires(true)]
#[ensures(true)]
fn f(a: [u8; 2]) {
    every(a);
    assert!(a[0] <= 255);
}

fn main() {}
