//@compile-flags: -C debug-assertions=off -A dead_code -A unused_variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The false law of `X` is proved with that of `Y::Item<X>`, which is proved with that of `X`. The bound
// `T: M` that `through` states gives the law of `T::Item<X>` and does not say that it rests on that of `X`.

use thrust_macros::{context, ensures, law, lemma, predicate, requires};
use thrust_models::Model;

trait L: Model {
    #[predicate]
    fn r(x: i64) -> bool;
    #[predicate]
    fn q(x: i64) -> bool;

    #[law]
    #[ensures(Self::r(x) ==> Self::q(x))]
    fn always(x: i64) {}
}

#[lemma]
#[requires(true)]
#[ensures(U::r(x) ==> U::q(x))]
fn by_law<U: L>(x: i64) {}

#[requires(U::r(x))]
#[ensures(U::q(x))]
fn client<U: L>(x: i64) {}

trait M: Model {
    type Item<U: L>: L; //~ ERROR: laws come with the bound `<Self as M>::Item<U>: L` of an associated type and with its where-clause `U: L`
}

struct Wrap<T>(T);

impl<T: Model> Model for Wrap<T> {
    type Ty = Wrap<T::Ty>;
}

#[context]
impl<U: L> L for Wrap<U> {
    #[predicate]
    fn r(x: i64) -> bool {
        U::r(x)
    }
    #[predicate]
    fn q(x: i64) -> bool {
        U::q(x)
    }

    #[law]
    fn always(x: i64) {
        by_law::<U>(x);
    }
}

struct Y;

impl Model for Y {
    type Ty = Y;
}

impl M for Y {
    type Item<U: L> = Wrap<U>;
}

struct X;

impl Model for X {
    type Ty = X;
}

#[lemma]
#[requires(true)]
#[ensures(<T::Item<X> as L>::r(x) ==> <T::Item<X> as L>::q(x))]
fn through<T: M>(x: i64) {}

#[context]
impl L for X {
    #[predicate]
    fn r(x: i64) -> bool {
        true
    }
    #[predicate]
    fn q(x: i64) -> bool {
        false
    }

    #[law]
    fn always(x: i64) {
        through::<Y>(x);
    }
}

fn main() {
    client::<X>(1);
}
