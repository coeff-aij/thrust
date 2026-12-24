//@compile-flags: -C debug-assertions=off -A dead_code -A unused_variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The law of `Wrap<T>` is proved with the laws `T: Node` gives, that of `T::Value` among them. The value
// of `X` is `Wrap<X>`, so there the law, which does not hold, would be proved by itself.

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

trait Node: Model {
    type Child: Node;
    type Value: L;

    #[predicate]
    fn p(x: i64) -> bool;

    #[law]
    #[ensures(Self::p(x) && <Self::Value as L>::r(x) && !<Self::Value as L>::q(x))]
    fn value(x: i64) {}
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
impl<T: Node> L for Wrap<T> { //~ ERROR: the proof of the laws of `<Wrap<X> as L>` rests on these laws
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
        mention::<T>(x)
    }
}

struct X;

impl Model for X {
    type Ty = X;
}

#[lemma]
#[ensures(T::p(x) || !T::p(x))]
#[requires(true)]
fn mention<T: Node>(x: i64) {}

impl Node for X {
    type Child = X;
    type Value = Wrap<X>;

    #[predicate]
    fn p(x: i64) -> bool {
        true
    }
}

#[requires(U::r(x))]
#[ensures(U::q(x))]
fn client<U: L>(x: i64) {}

fn main() {
    client::<Wrap<X>>(1);
}
