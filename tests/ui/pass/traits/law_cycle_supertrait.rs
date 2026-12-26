//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `fail/traits/law_cycle_supertrait.rs` without the supertrait `L`: the blanket impl gives it to every
// `T: M`, also at a type parameter.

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

trait M {}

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
impl M for X {}

#[requires(T::r())]
#[ensures(T::q())]
fn by_law<T: L>() {}

#[requires(T::r())]
#[ensures(T::q())]
fn client<T: M>() {
    by_law::<T>();
}

fn main() {
    client::<X>();
}
