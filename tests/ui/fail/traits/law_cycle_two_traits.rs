//@compile-flags: -C debug-assertions=off -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// Each of two false laws is proved from the other: `T: M` gives both `T: A` and `T: B`, and at `X`
// they are given by the impls whose laws are being proved.

use thrust_macros::{context, ensures, law, lemma, predicate, requires};

trait A {
    #[predicate]
    fn a() -> bool;

    #[law]
    #[ensures(Self::a() && !Self::a())]
    fn a_false() {}
}

trait B {
    #[predicate]
    fn b() -> bool;

    #[law]
    #[ensures(Self::b() && !Self::b())]
    fn b_false() {}
}

trait M: A + B {}

#[lemma]
#[requires(true)]
#[ensures(U::a() || !U::a())]
fn mention_a<U: A>() {}

#[lemma]
#[requires(true)]
#[ensures(U::b() || !U::b())]
fn mention_b<U: B>() {}

#[context]
impl<T: M> A for T { //~ ERROR: rests on these laws
    #[predicate]
    fn a() -> bool {
        true
    }

    #[law]
    fn a_false() {
        mention_b::<T>()
    }
}

#[context]
impl<T: M> B for T {
    #[predicate]
    fn b() -> bool {
        true
    }

    #[law]
    fn b_false() {
        mention_a::<T>()
    }
}

struct X;
impl M for X {}

#[requires(U::a())]
#[ensures(true)]
fn client<U: A>() {
    assert!(false);
}

fn main() {
    client::<X>();
}
