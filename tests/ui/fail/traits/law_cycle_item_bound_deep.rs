//@compile-flags: -C debug-assertions=off -A dead_code -A unused_variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `law_cycle_item_bound.rs` where the law comes back through the associated types of two impls: the
// law of `Wrap<T>` is proved with that of the value of `T::Child`, which at `X` is `Y<X>`, whose value
// is `Wrap<X>`.

use thrust_macros::{context, ensures, law, lemma, predicate, requires};
use thrust_models::Model;

trait L: Model {
    #[predicate]
    fn r(x: i64) -> bool;

    #[law]
    #[ensures(Self::r(x) && !Self::r(x))]
    fn never(x: i64) {}
}

trait Node: Model {
    type Child: Node;
    type Value: L;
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
impl<T: Node> L for Wrap<T> { //~ ERROR: rests on these laws
    #[predicate]
    fn r(x: i64) -> bool {
        true
    }

    #[law]
    fn never(x: i64) {
        mention::<<T::Child as Node>::Value>(x)
    }
}

struct Y<T>(T);

impl<T: Model> Model for Y<T> {
    type Ty = Y<T::Ty>;
}

impl<T: Node> Node for Y<T> {
    type Child = T;
    type Value = Wrap<T>;
}

struct X;

impl Model for X {
    type Ty = X;
}

impl Node for X {
    type Child = Y<X>;
    type Value = Wrap<Y<X>>;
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
