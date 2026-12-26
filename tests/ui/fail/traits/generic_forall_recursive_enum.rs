//@compile-flags: -Adead_code -C debug-assertions=off

// A `forall` over an enum that recurs in its own payload: at `usize` no finite formula states that the
// values of the type parameter in it are `>= 0`, which its proof from the law needs.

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
    //~^ ERROR: `main` uses the contract of `every_leaf::<usize>` at types where it cannot be stated
    every_leaf(3usize);
}
