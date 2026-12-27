//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A `forall` over `T::Ty` is used at a value that the program has and does not read, `o`: it is one of the
// values of the type that stands for `T`, in an enum's payload and in an array inside another too. The
// trusted `exists` of `wrap` binds an enum that recurs in its own payload, whose values at `usize` no
// finite formula states.

use thrust_macros::{context, ensures, predicate, requires};
use thrust_models::{exists, forall, Model};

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

impl Good for Option<usize> {
    #[predicate]
    fn good(x: Self) -> bool {
        match x {
            Some(n) => n >= 0,
            None => true,
        }
    }
}

impl Good for [[i64; 2]; 1] {
    #[predicate]
    fn good(x: Self) -> bool {
        x[0].len() == 2
    }
}

#[thrust::trusted]
#[context]
#[requires(true)]
#[ensures(forall(|x: T::Ty| T::good(x)))]
fn every<T: Good>(t: T) {}

#[thrust::trusted]
#[context]
#[requires(true)]
#[ensures(exists(|t: Tree<T::Ty>| t == Tree::Leaf(x)))]
fn wrap<T: Model>(x: T) {}

#[requires(true)]
#[ensures(<Option<usize> as Good>::good(o))]
fn payload(o: Option<usize>, p: Option<usize>) {
    every(p);
}

#[requires(true)]
#[ensures(<[[i64; 2]; 1] as Good>::good(o))]
fn nested_array(o: [[i64; 2]; 1], p: [[i64; 2]; 1]) {
    every(p);
}

#[requires(true)]
#[ensures(true)]
fn tree(n: usize) {
    wrap(n);
}

fn main() {}
