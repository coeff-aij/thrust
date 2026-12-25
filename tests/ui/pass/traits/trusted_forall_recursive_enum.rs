//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A trusted contract that binds an enum that recurs in its own payload is used at `bool`, whose values
// have no facts to state.

use thrust_macros::{context, ensures, predicate, requires};
use thrust_models::{forall, Model};

enum Tree<T> {
    Leaf(T),
    Node(Box<Tree<T>>),
}

impl<T: Model> Model for Tree<T> {
    type Ty = Tree<T::Ty>;
}

trait Good: Model + Sized {
    #[predicate]
    fn good(x: Self) -> bool;
}

impl Good for bool {
    #[predicate]
    fn good(x: Self) -> bool {
        x || !x
    }
}

#[context]
#[predicate]
fn leaf_good<T: Good>(t: Tree<T>) -> bool {
    match t {
        Tree::Leaf(x) => T::good(x),
        Tree::Node(_) => true,
    }
}

#[thrust::trusted]
#[context]
#[requires(forall(|x: T::Ty| T::good(x)))]
#[ensures(forall(|t: Tree<T::Ty>| leaf_good::<T>(t)))]
fn every_leaf<T: Good>(_: T) {}

fn main() {
    every_leaf(true);
}
