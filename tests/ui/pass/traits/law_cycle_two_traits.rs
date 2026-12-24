//@check-pass
//@compile-flags: -C debug-assertions=off -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The impls of `fail/traits/law_cycle_two_traits.rs`, whose laws `T: M` gives to each other's proof,
// but neither proof takes the other.

use thrust_macros::{ensures, law, predicate, requires};

trait A {
    #[predicate]
    fn a() -> bool;

    #[law]
    #[ensures(Self::a())]
    fn a_holds() {}
}

trait B {
    #[predicate]
    fn b() -> bool;

    #[law]
    #[ensures(Self::b())]
    fn b_holds() {}
}

trait M: A + B {}

impl<T: M> A for T {
    #[predicate]
    fn a() -> bool {
        true
    }
}

impl<T: M> B for T {
    #[predicate]
    fn b() -> bool {
        true
    }
}

struct X;
impl M for X {}

#[requires(true)]
#[ensures(U::a() && U::b())]
fn client<U: A + B>() {}

fn main() {
    client::<X>();
}
