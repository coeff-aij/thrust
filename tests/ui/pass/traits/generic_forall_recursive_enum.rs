//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `forall`s over an enum that recurs in its own payload and holds an integer of its own: they are used
// at the type parameter itself, at `bool`, whose values have no facts to state, and at `usize`, where no
// finite formula states those of a `Tree<usize>`: a tree that the program has is one of its values.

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

impl Good for usize {
    #[predicate]
    fn good(x: Self) -> bool {
        x >= 0
    }

    fn all_good(x: Self) {}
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
#[predicate]
fn leaf_good<T: Good>(t: Tree<T>) -> bool {
    match t {
        Tree::Leaf(x, _) => T::good(x),
        Tree::Node(_) => true,
    }
}

#[context]
#[requires(true)]
#[ensures(forall(|t: Tree<T::Ty>| leaf_good::<T>(t)))]
fn every_tree<T: Good>(_: T) {}

#[requires(true)]
#[ensures(leaf_good::<usize>(t))]
fn at_value(t: Tree<usize>) {
    every_tree(3usize);
}

#[context]
#[requires(true)]
#[ensures(T::good(x))]
fn at_parameter<T: Good + Copy>(x: T) {
    every_leaf(x);
}

fn main() {
    every_leaf(true);
    at_value(Tree::Leaf(3, 4));
}
