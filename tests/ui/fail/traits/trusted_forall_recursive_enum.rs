//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `pass/traits/trusted_forall_recursive_enum.rs`: at `usize` the contract asks that every
// value `x` ranges over is good, and the range may hold `-1`, which is not. Were `x` to range over the
// values `>= 0` and `t` over every tree, the contract would say of `Leaf(-1)` what it asks of the values
// `>= 0` only.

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

impl Good for usize {
    #[predicate]
    fn good(x: Self) -> bool {
        x >= 0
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
    every_leaf(3usize);
}
