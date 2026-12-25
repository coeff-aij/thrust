//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `traits/law_blanket_supertrait.rs` with items marked `default`: they are opaque in the proof of the
// impl's law, and take no law from the `T: L` that `T: M` implies.

#![feature(specialization)]
#![allow(incomplete_features)]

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
    default fn r() -> bool {
        true
    }
    #[predicate]
    default fn q() -> bool {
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
