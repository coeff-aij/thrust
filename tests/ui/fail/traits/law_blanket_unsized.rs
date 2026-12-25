//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The proof of a law at a blanket impl that covers unsized types reads the impl's own predicates.
// rustc resolves no item of such an impl at `T`, where it could be a trait object.

use thrust_macros::{ensures, law, predicate, requires};

trait L {
    #[predicate]
    fn r() -> bool;
    #[predicate]
    fn q() -> bool;

    #[law]
    #[ensures(Self::r() ==> Self::q())]
    fn always() {}
}

impl<T: ?Sized> L for T {
    #[predicate]
    fn r() -> bool {
        true
    }
    #[predicate]
    fn q() -> bool {
        false
    }
}

#[requires(T::r())]
#[ensures(T::q())]
fn by_law<T: ?Sized + L>() {}

fn main() {
    by_law::<[i64]>();
}
