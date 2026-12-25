//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A predicate at a type parameter without a bound is the body of the one impl selected, also where
// the impl covers unsized types: a trait with a predicate has no trait objects.

use thrust_macros::{ensures, predicate};

trait L {
    #[predicate]
    fn r() -> bool;
}

impl<T: ?Sized> L for T {
    #[predicate]
    fn r() -> bool {
        false
    }
}

#[ensures(<T as L>::r())]
fn holds<T: ?Sized>() {}

fn main() {
    holds::<[i64]>();
}
