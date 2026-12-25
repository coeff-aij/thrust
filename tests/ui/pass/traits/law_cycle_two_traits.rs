//@check-pass
//@compile-flags: -C debug-assertions=off -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The impls of `fail/traits/law_cycle_two_traits.rs`, where the proof of one law takes the other, which
// is proved without it.

use thrust_macros::{context, ensures, law, lemma, predicate, requires};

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

trait M {}

#[lemma]
#[requires(true)]
#[ensures(U::b())]
fn by_b<U: B>() {}

#[context]
impl<T: M> A for T {
    #[predicate]
    fn a() -> bool {
        <T as B>::b()
    }

    #[law]
    fn a_holds() {
        by_b::<T>()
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
