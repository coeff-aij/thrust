//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A limit of the check for laws proved by themselves: the impl of `M` for `X` gives the law of `X: L`,
// which the blanket impl gives from that very impl. `pass/traits/law_cycle_supertrait.rs` has the way
// out.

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
        true
    }
}

struct X;
impl M for X {} //~ ERROR: a law may be proved by itself

#[requires(T::r())]
#[ensures(T::q())]
fn by_law<T: L>() {}

fn main() {
    by_law::<X>();
}
