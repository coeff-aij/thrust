//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `moved_is_good` is proved for a type parameter, whose law holds of `T::moved(x)` as of every `T`. At
// `[i64; 2]` the value of `moved` is checked to have length 2, where the argument has.

use thrust_macros::{context, ensures, law, logic, predicate, requires};
use thrust_models::Model;

trait Good: Model + Sized {
    #[predicate]
    fn good(x: Self) -> bool;

    #[logic]
    fn moved(x: Self) -> Self;

    #[law]
    #[ensures(Self::good(x))]
    fn all_good(x: Self);
}

impl Good for [i64; 2] {
    #[predicate]
    fn good(x: Self) -> bool {
        x.len() == 2
    }

    #[logic]
    fn moved(x: Self) -> Self {
        x.subsequence(1, 2).push(x[0])
    }

    fn all_good(x: Self) {}
}

#[context]
#[requires(true)]
#[ensures(T::good(T::moved(x)))]
fn moved_is_good<T: Good>(x: T) {}

fn main() {
    let z = 0i64;
    moved_is_good([z, z]);
    assert!(z == 0);
}
