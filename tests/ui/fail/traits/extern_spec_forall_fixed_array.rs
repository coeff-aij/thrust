//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The extern spec binds a recursive enum over `T`, so at `[i64; 2]` it is read as it is written, and as a
// whole: its `requires` asks of every sequence what its `ensures` says of every leaf. With the length
// of `[i64; 2]` in the `requires` alone it would say of any sequence that it has length 2.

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

impl Good for [i64; 2] {
    #[predicate]
    fn good(x: Self) -> bool {
        x.len() == 2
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

#[thrust::extern_spec_fn]
#[context]
#[requires(forall(|y: T::Ty| T::good(y)))]
#[ensures(result == x && forall(|t: Tree<T::Ty>| leaf_good::<T>(t)))]
fn _spec<T: Good>(x: T) -> T {
    std::convert::identity(x)
}

fn main() {
    let z = 0i64;
    std::convert::identity([z, z]);
    assert!(z == 1);
}
