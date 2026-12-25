//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `T: M` implies `T: L`, which is this very impl: the proof of its law reads the impl's own
// predicates, and does not take the law of `T: L`.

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

trait M: L {}

impl<T: M> L for T {
    #[predicate]
    fn r() -> bool {
        true
    }
    #[predicate]
    fn q() -> bool {
        false
    }
}

struct X;
impl M for X {}

#[requires(T::r())]
#[ensures(T::q())]
fn by_law<T: L>() {}

fn main() {
    by_law::<X>();
}
