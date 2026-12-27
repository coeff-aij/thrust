//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `pass/traits/generic_ensures_result_payload.rs`: the payload is `>= 0`, and may be 0.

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
#[ensures(forall(|n: <usize as Model>::Ty| result == Some(n) ==> n + 1 >= 2))]
fn at_usize(n: usize) -> Option<usize> {
    wrap(n)
}

fn main() {}
