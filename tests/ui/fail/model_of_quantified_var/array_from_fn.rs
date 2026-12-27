//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A dead_code -A unused_variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The variables are those of `Array::from_fn`: the arrays are equal where `W<U>` has one value.

use std::marker::PhantomData;

use thrust_macros::{ensures, requires};
use thrust_models::{model::{Array, Int}, Model};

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

#[requires(true)]
#[ensures(
    Array::from_fn(|a: W<U>| Array::from_fn(|b: W<U>| a))
        == Array::from_fn(|a: W<U>| Array::from_fn(|b: W<U>| b))
)]
fn g<U>() {}

fn main() {
    g::<NoModel>();
    assert!(false);
}
