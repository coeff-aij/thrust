//@compile-flags: -C debug-assertions=off -A dead_code -A unused_variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `law_cycle_item_bound.rs` with an associated type that has a parameter: whatever `A` is, the law of
// `X::Item<A>` is that of `Wrap<X>`.

use thrust_macros::{context, ensures, law, lemma, predicate, requires};
use thrust_models::Model;

trait L: Model {
    #[predicate]
    fn r(x: i64) -> bool;

    #[law]
    #[ensures(Self::r(x) && !Self::r(x))]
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

impl M for X { //~ ERROR: a law may be proved by itself
    type Item<A: Model> = Wrap<X>;
}

#[requires(true)]
#[ensures(true)]
fn client<U: L>(x: i64) {
    mention::<U>(x);
    assert!(false);
}

fn main() {
    client::<Wrap<X>>(1);
}
