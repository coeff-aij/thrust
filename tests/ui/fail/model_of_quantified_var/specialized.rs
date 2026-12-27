//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The impl of `Model` for `W<One>` specializes the other, so the bound does not decide the model.
#![feature(specialization)]
#![allow(incomplete_features)]

use std::marker::PhantomData;

use thrust_macros::{ensures, requires};
use thrust_models::{forall, model::Int, Model};

#[derive(PartialEq)]
struct One;

impl Model for One {
    type Ty = One;
}

struct W<T>(PhantomData<T>);

impl<T: Model> PartialEq for W<T> {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl<T: Model> Model for W<T> {
    default type Ty = One;
}

impl Model for W<One> {
    type Ty = Int;
}

#[requires(true)]
#[ensures(forall(|a: W<U>, b: W<U>| a == b))]
fn g<U: Model>() {}

fn main() {
    g::<One>();
    assert!(false);
}
