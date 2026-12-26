//@check-pass
//@compile-flags: -C debug-assertions=off -A dead_code -A unused_variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The law of `X::Item<A>` is that of `Pair<A>`, whose proof takes no law; that `Pair<A>` has one is read
// from the where-clause of `Item`. `fail/traits/law_cycle_generic_item.rs` has a cycle.

use thrust_macros::{context, ensures, law, lemma, predicate, requires};
use thrust_models::Model;

trait L: Model {
    #[predicate]
    fn r(x: i64) -> bool;

    #[law]
    #[ensures(Self::r(x))]
    fn holds(x: i64) {}
}

trait M: Model {
    type Item<A: Model>: L;
}

#[lemma]
#[requires(true)]
#[ensures(U::r(x) || !U::r(x))]
fn mention<U: L>(x: i64) {}

struct Wrap<T>(T);

impl<T: Model> Model for Wrap<T> {
    type Ty = Wrap<T::Ty>;
}

#[context]
impl<T: M> L for Wrap<T> {
    #[predicate]
    fn r(x: i64) -> bool {
        true
    }

    #[law]
    fn holds(x: i64) {
        mention::<T::Item<T>>(x)
    }
}

struct X;

impl Model for X {
    type Ty = X;
}

struct Pair<A>(A);

impl<A: Model> Model for Pair<A> {
    type Ty = Pair<A::Ty>;
}

impl<A: Model> L for Pair<A> {
    #[predicate]
    fn r(x: i64) -> bool {
        true
    }
}

impl M for X {
    type Item<A: Model> = Pair<A>;
}

#[requires(true)]
#[ensures(true)]
fn client<U: L>(x: i64) {
    mention::<U>(x);
}

fn main() {
    client::<Wrap<X>>(1);
}
