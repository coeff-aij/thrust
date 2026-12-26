//@compile-flags: -Adead_code -C debug-assertions=off

// The extern spec of another crate's function that binds an enum that recurs in its own payload speaks
// at `usize` of every integer, and the precondition of `needs`, which the `pre!` names, of the values
// of `usize` only: together they would say that `Leaf(-1)` is good.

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

#[context]
#[predicate]
fn every_good<T: Good>(_y: T) -> bool {
    forall(|x: <T as Model>::Ty| T::good(x))
}

#[thrust::trusted]
#[context]
#[requires(every_good::<T>(x))]
#[ensures(true)]
fn needs<T: Good>(x: T) {}

#[thrust::extern_spec_fn]
#[context]
#[requires(thrust_macros::pre!(needs::<T>(x)))] //~ ERROR: `needs::<usize>` binds a variable over the values of a type parameter
#[ensures(forall(|t: Tree<T::Ty>| leaf_good::<T>(t)))]
fn _extern_spec_identity<T: Good>(x: T) -> T {
    std::convert::identity(x)
}

fn main() {
    let z = 0i64;
    std::convert::identity(3usize);
    assert!(z == 1);
}
