//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `pass/traits/extern_spec_forall_recursive_enum.rs` with a `good` that only integers
// `>= 0` satisfy: were `every_good` to speak of the values of `usize` and the `ensures` of every
// `Leaf`, the call would assume that `Leaf(-1)` is good, and the wrong assertion would verify.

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

#[thrust::extern_spec_fn]
#[context]
#[requires(every_good::<T>(x))]
#[ensures(forall(|t: Tree<T::Ty>| leaf_good::<T>(t)))]
fn _extern_spec_identity<T: Good>(x: T) -> T {
    std::convert::identity(x)
}

fn main() {
    let z = 0i64;
    std::convert::identity(3usize);
    assert!(z == 1);
}
