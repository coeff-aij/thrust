//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A generic iterator over an enum that recurs in its own payload and holds an integer: `next` and `for`
// use the laws of `produces`, whose variables are sequences of such enums.

enum Tree<T> {
    Leaf(T),
    Node(Box<Tree<T>>),
}

impl<T: thrust_models::Model> thrust_models::Model for Tree<T> {
    type Ty = Tree<T::Ty>;
}

fn count<I: Iterator<Item = Tree<usize>> + IteratorSpec>(it: I) -> i64 {
    let mut n = 0i64;
    for _t in it {
        n = 1;
    }
    n
}

fn head<I: Iterator<Item = Tree<usize>> + IteratorSpec>(mut it: I) -> Option<Tree<usize>> {
    it.next()
}

fn main() {
    count(vec![Tree::Leaf(1usize)].into_iter());
    head(vec![Tree::Leaf(1usize)].into_iter());
}
