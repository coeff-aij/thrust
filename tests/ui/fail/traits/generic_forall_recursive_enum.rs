//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `pass/traits/generic_forall_recursive_enum.rs`: at `usize` the variable `t` ranges only
// over the values of `Tree<usize>`, which no finite formula states. Were it to range over every tree,
// `Leaf(-1, 0)` would be good, and the wrong assertion would verify.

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

#[context]
#[requires(true)]
#[ensures(forall(|t: Tree<T::Ty>, x: T::Ty, n: u64| t == Tree::Leaf(x, n) ==> T::good(x)))]
fn every_leaf<T: Good>(_: T) {}

fn main() {
    let z = 0i64;
    every_leaf(3usize);
    assert!(z == 1);
}
