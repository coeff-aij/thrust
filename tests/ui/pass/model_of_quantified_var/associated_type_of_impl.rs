//@check-pass
//@compile-flags: -C debug-assertions=off -A dead_code -A unused_variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// As the failing test, where `X` has a model.

use std::marker::PhantomData;

use thrust_macros::{ensures, requires};
use thrust_models::{forall, model::Int, Model};

#[derive(PartialEq)]
struct One;

impl Model for One {
    type Ty = One;
}

struct NoModel;

struct W<T>(PhantomData<T>);

impl<T> PartialEq for W<T> {
    #[thrust::trusted]
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl<T: Model> Model for W<T> {
    type Ty = One;
}

impl Model for W<NoModel> {
    type Ty = Int;
}

trait Run {
    type B: PartialEq;

    #[requires(true)]
    #[ensures(forall(|a: Self::B, b: Self::B| a == b))]
    fn run();
}

struct R<X>(PhantomData<X>);

impl<X> Run for R<X> {
    type B = W<X>;

    fn run() {}
}

fn main() {
    <R<i64> as Run>::run();
}
