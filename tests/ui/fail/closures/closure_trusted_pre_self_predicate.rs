//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// The twin of `pass/closures/closure_trusted_pre_self_predicate.rs`: the `pre!` does not hold at
// the call.

use thrust_macros::{ensures, predicate, requires};
pub struct S<F>(F);

impl<F: Fn(i32)> S<F> {
    #[predicate]
    fn ok(f: F, x: i32) -> bool {
        thrust_macros::pre!(f(x))
    }

    #[thrust::trusted]
    #[requires(Self::ok(f, x))]
    #[ensures(true)]
    fn apply(f: F, x: i32) {
        f(x)
    }
}

fn main() {
    S::apply(|x: i32| assert!(x > 0), 0);
}
