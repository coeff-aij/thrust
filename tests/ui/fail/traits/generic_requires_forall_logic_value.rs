//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The value of a trait's logic function is of the sort of `T` and need not be a value of the type that
// stands for `T`: `low` gives `Some(-1)`. Were the `forall` to range over the values of `Option<usize>`,
// the call would give that `Some(-1)` is good.

use thrust_macros::{context, ensures, logic, predicate, requires};
use thrust_models::{forall, Model};

trait Good: Model + Sized {
    #[predicate]
    fn good(x: Self) -> bool;
}

impl Good for Option<usize> {
    #[predicate]
    fn good(x: Self) -> bool {
        match x {
            Some(n) => n >= 0,
            None => true,
        }
    }
}

trait Low: Good {
    #[logic]
    fn low(z: usize) -> Self;
}

impl Low for Option<usize> {
    #[logic]
    fn low(z: usize) -> Self {
        Some(z - 1)
    }
}

#[context]
#[requires(forall(|x: T::Ty| T::good(x)))]
#[ensures(T::good(T::low(z)))]
fn lows<T: Low>(_t: T, z: usize) {}

fn main() {
    let z = 0i64;
    lows(Some(0usize), 0usize);
    assert!(z == 1);
}
