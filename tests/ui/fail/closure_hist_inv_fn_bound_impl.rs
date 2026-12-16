//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// An `Fn` bound on one method does not make the `hist_inv!` relation of the impl's parameter the
// equality of states: the relation is shared by every method of the impl, and another may bound
// the parameter by `FnMut` only.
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
}

fn main() {}
