//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// An `FnMut` bound on the impl that declares the parameter does not make its `hist_inv!` relation
// the equality of states, as an `Fn` bound does.
use thrust_macros::{ensures, requires};
struct W<F>(F);

impl<F: FnMut() -> i64> W<F> {
    #[requires(thrust_macros::hist_inv!(f, g))]
    #[ensures(f == g)]
    fn same(f: F, g: F) {}
}

fn main() {}
