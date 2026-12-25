//@check-pass
//@compile-flags: -C debug-assertions=off -A dead_code -A unused_variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The law of `Wrap<T>` is proved with the law of `T::Value`, which `T: Node` gives, and that of
// `fail/traits/law_cycle_item_bound.rs` by itself. An associated type may come back to its own type
// (`Child`) in a trait that no laws come with; `fail/traits/law_cycle_item_own_type.rs` has the other
// case.

use thrust_macros::{context, ensures, law, lemma, predicate, requires};
use thrust_models::Model;

trait L: Model {
    #[predicate]
    fn r(x: i64) -> bool;
    #[predicate]
    fn q(x: i64) -> bool;

    #[law]
    #[requires(Self::r(x))]
    #[ensures(Self::q(x))]
    fn always(x: i64) {}
}

trait Tree: Model {
    type Child: Tree;
}

trait Node: Tree {
    type Value: L;
}

impl L for i64 {
    #[predicate]
    fn r(x: i64) -> bool {
        x > 0
    }
    #[predicate]
    fn q(x: i64) -> bool {
        x > 0
    }
}

struct Wrap<T>(T);

impl<T: Model> Model for Wrap<T> {
    type Ty = Wrap<T::Ty>;
}

#[context]
impl<T: Node> L for Wrap<T> {
    #[predicate]
    fn r(x: i64) -> bool {
        <T::Value as L>::r(x)
    }
    #[predicate]
    fn q(x: i64) -> bool {
        <T::Value as L>::q(x)
    }

    #[law]
    fn always(x: i64) {
        by_law::<T::Value>(x)
    }
}

struct X;

impl Model for X {
    type Ty = X;
}

#[lemma]
#[requires(U::r(x))]
#[ensures(U::q(x))]
fn by_law<U: L>(x: i64) {}

struct Y<T>(T);

impl<T: Model> Model for Y<T> {
    type Ty = Y<T::Ty>;
}

impl<T: Tree> Tree for Y<T> {
    type Child = Y<T::Child>;
}

impl<T: Node> Node for Y<T> {
    type Value = Wrap<T>;
}

impl Tree for X {
    type Child = X;
}

impl Node for X {
    type Value = i64;
}

#[requires(U::r(x))]
#[ensures(U::q(x))]
fn client<U: L>(x: i64) {}

fn main() {
    client::<Wrap<Y<X>>>(1);
}
