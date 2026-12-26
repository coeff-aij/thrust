//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_CHECK_OVERFLOW=conversions THRUST_SOLVER=tests/thrust-pcsat-wrapper

// With `THRUST_CHECK_OVERFLOW` a variable over a type parameter's model is known to have the range of the
// integer that stands for it, in an enum's payload too: that no integer is 256 would give a contradiction.

use thrust_macros::{context, ensures, law, predicate, requires};
use thrust_models::{forall, Model};

trait Good: Model + Sized {
    #[predicate]
    fn good(x: Self) -> bool;

    #[law]
    #[ensures(Self::good(x))]
    fn all_good(x: Self);
}

impl Good for u8 {
    #[predicate]
    fn good(x: Self) -> bool {
        x != 256
    }

    fn all_good(x: Self) {}
}

#[context]
#[requires(true)]
#[ensures(forall(|x: Option<T::Ty>, y: T::Ty| x == Some(y) ==> T::good(y)))]
fn every<T: Good>(_t: T) {}

fn main() {
    let z = 0i64;
    every(3u8);
    assert!(z == 1);
}
