//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The value of `low` at `Option<usize>` is checked to have a payload `>= 0`, as the proof of
// `low_is_good` over a type parameter takes it for a value of the type.

use thrust_macros::{context, ensures, law, logic, predicate, requires};
use thrust_models::Model;

trait Good: Model + Sized {
    #[predicate]
    fn good(x: Self) -> bool;

    #[logic]
    fn low(n: usize) -> Self;

    #[law]
    #[ensures(Self::good(x))]
    fn all_good(x: Self);
}

impl Good for Option<usize> {
    #[predicate]
    fn good(x: Self) -> bool {
        match x {
            Some(n) => n >= 0,
            None => true,
        }
    }

    #[logic]
    fn low(n: usize) -> Self {
        Some(n)
    }

    fn all_good(x: Self) {
        if let Some(n) = x {
            let _n = n;
        }
    }
}

#[context]
#[requires(true)]
#[ensures(T::good(T::low(n)))]
fn low_is_good<T: Good>(_t: T, n: usize) {}

fn main() {
    let z = 0usize;
    low_is_good::<Option<usize>>(None, z);
    assert!(z == 0);
}
