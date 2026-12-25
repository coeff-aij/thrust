//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `low` applied outside its parameter's type, at -1: its value there is a fixed `Option<usize>`, with a
// payload `>= 0` like every other, and not `Some(-1)`, which the contract proved over `T` would
// contradict.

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
#[ensures(T::good(T::low(n - 1)))]
fn low_is_good<T: Good>(_t: T, n: usize) {}

fn main() {
    let z = 0usize;
    low_is_good::<Option<usize>>(None, z);
    assert!(z == 1);
}
