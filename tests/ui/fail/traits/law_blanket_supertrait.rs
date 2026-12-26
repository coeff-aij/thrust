//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `T: M` implies `T: L`, which is this very impl: the proof of its law reads the impl's own
// predicates, and does not take the law of `T: L`. `fail/traits/law_cycle_supertrait.rs` implements `M`.

use thrust_macros::{ensures, law, predicate};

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

fn main() {}
