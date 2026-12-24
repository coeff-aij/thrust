//@compile-flags: -Adead_code -Aunused -C debug-assertions=false

// A law is assumed for every value of its parameters, both components of a `&mut` included,
// while its proof only has to hold for the final value its body leaves. A law that takes a
// `&mut` is rejected, as a lemma is.
use thrust_macros::{context, ensures, law, predicate, requires};
use thrust_models::model::Int;
use thrust_models::Model;

trait L: Model {
    #[predicate]
    fn seven(self) -> bool;

    #[law]
    #[ensures(Self::seven(!a))]
    fn set(a: &mut Self); //~ ERROR: a law cannot take or return a `&mut`
}

#[derive(Clone, Copy)]
struct A(i64);

impl Model for A {
    type Ty = (Int,);
}

impl L for A {
    #[predicate]
    fn seven(self) -> bool {
        self.0 == 7
    }

    fn set(a: &mut A) { //~ ERROR: a law cannot take or return a `&mut`
        a.0 = 7;
    }
}

#[context]
#[requires(true)]
#[ensures(T::seven(*x))]
fn g<T: L>(x: &T) {}

fn main() {}
