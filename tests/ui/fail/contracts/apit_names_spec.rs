//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

use thrust_macros::{ensures, impl_trait_names, predicate, requires};
trait Positive {
    #[predicate]
    fn holds(self) -> bool;
}

impl Positive for i64 {
    #[predicate]
    fn holds(self) -> bool {
        self > 0
    }
}

// `T` names the type of the `impl Positive` parameter in the precondition.
#[requires(T::holds(*x))]
#[ensures(result == n)]
#[impl_trait_names(T)]
fn id_if_positive(x: &impl Positive, n: i64) -> i64 {
    n
}

fn main() {
    assert!(id_if_positive(&0i64, 7) == 7);
}
