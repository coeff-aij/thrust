//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The `ensures` of `wrap` speaks at `usize` of the payloads `>= 0`, and the result of a run has one:
// the call says so, and `at_usize` need not read the payload.

use thrust_macros::{context, ensures, law, predicate, requires};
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
        x + 1 >= 1
    }

    fn all_good(x: Self) {}
}

#[context]
#[requires(true)]
#[ensures(forall(|x: T::Ty| result == Some(x) ==> T::good(x)))]
fn wrap<T: Good>(x: T) -> Option<T> {
    Some(x)
}

#[context]
#[requires(true)]
#[ensures(forall(|n: <usize as Model>::Ty| result == Some(n) ==> n + 1 >= 1))]
fn at_usize(n: usize) -> Option<usize> {
    wrap(n)
}

fn main() {}
