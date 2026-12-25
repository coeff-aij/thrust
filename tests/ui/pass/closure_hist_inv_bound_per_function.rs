//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The `hist_inv!` relation of a closure parameter is the equality of states in a function that
// bounds it by `Fn`, on the function as well as on the impl; another method of the impl that
// bounds it by `FnMut` has a relation of its own, without that law.
use thrust_macros::{ensures, requires};
struct W<F>(F);

impl<F> W<F> {
    #[requires(thrust_macros::hist_inv!(f, g))]
    #[ensures(f == g)]
    fn same(f: F, g: F)
    where
        F: Fn() -> i64,
    {
    }

    #[requires(thrust_macros::hist_inv!(f, g))]
    #[ensures(thrust_macros::hist_inv!(f, g))]
    fn later(f: F, g: F)
    where
        F: FnMut() -> i64,
    {
    }
}

fn main() {}
