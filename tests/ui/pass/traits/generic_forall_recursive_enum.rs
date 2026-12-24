//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `forall`s over an enum that recurs in its own payload and holds an integer of its own: they are used
// at the type parameter itself and at `bool`, whose values have no facts to state.

use thrust_macros::{context, ensures, law, predicate, requires};
use thrust_models::{forall, Model};

enum Tree<T> {
    Leaf(T, u64),
    Node(Box<Tree<T>>),
}

impl<T: Model> Model for Tree<T> {
    type Ty = Tree<T::Ty>;
}

trait Good: Model + Sized {
    #[predicate]
    fn good(x: Self) -> bool;

    #[law]
    #[ensures(Self::good(x))]
    fn all_good(x: Self);
}

impl Good for bool {
    #[predicate]
    fn good(x: Self) -> bool {
        x || !x
    }

    fn all_good(x: Self) {}
}

#[context]
#[requires(true)]
#[ensures(forall(|t: Tree<T::Ty>, x: T::Ty, n: u64| t == Tree::Leaf(x, n) ==> T::good(x)))]
fn every_leaf<T: Good>(_: T) {}

#[context]
#[requires(true)]
#[ensures(T::good(x))]
fn at_parameter<T: Good + Copy>(x: T) {
    every_leaf(x);
}

fn main() {
    every_leaf(true);
}
