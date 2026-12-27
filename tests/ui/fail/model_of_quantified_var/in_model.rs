//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A dead_code -A unused_variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// `S<U>` has the same model for every `U`, a struct that holds `W<U>`.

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

struct Holder<T>(W<T>);

struct S<T>(PhantomData<T>);

impl<T> PartialEq for S<T> {
    #[thrust::trusted]
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl<T> Model for S<T> {
    type Ty = Holder<T>;
}

#[requires(true)]
#[ensures(forall(|a: S<U>, b: S<U>| a == b))]
fn g<U>() {}

fn main() {
    g::<NoModel>();
    assert!(false);
}
