//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// A `requires` that also calls a trait's predicate at a type parameter: the `pre!` written beside
// it counts as stated.

use thrust_macros::{ensures, predicate, requires};
use thrust_models::Model;

trait Positive
where
    Self: Model,
{
    #[predicate]
    fn ok(self) -> bool;
}

impl Positive for i32 {
    #[predicate]
    fn ok(self) -> bool {
        self > 0
    }
}

#[thrust::trusted]
#[requires(T::ok(t) && thrust_macros::pre!(f(x)))]
#[ensures(true)]
fn apply_pre<T: Positive, F: Fn(i32)>(t: T, f: F, x: i32) {
    f(x)
}

fn main() {
    apply_pre(1, |x: i32| assert!(x > 0), 1);
}
