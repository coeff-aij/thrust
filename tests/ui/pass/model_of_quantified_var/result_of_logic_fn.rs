//@check-pass
//@compile-flags: -C debug-assertions=off -A dead_code -A unused_variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// As the failing test, where `U` has a model.

use std::marker::PhantomData;

use thrust_macros::{ensures, logic, requires};
use thrust_models::{model::Int, Model};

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

trait Tr {
    type O: PartialEq;

    #[logic]
    fn value(n: i64) -> Self::O;
}

#[requires(true)]
#[ensures(X::value(m) == X::value(n))]
fn g<U, X: Tr<O = W<U>>>(m: i64, n: i64) {}

struct Id;

impl Tr for Id {
    type O = W<i64>;

    #[logic]
    fn value(n: i64) -> W<i64> {
        One {}
    }
}

fn main() {
    g::<i64, Id>(0, 1);
}
