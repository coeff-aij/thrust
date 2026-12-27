//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The predicate quantifies over its own parameter, and the contract calls it at `W<U>`.

use std::marker::PhantomData;

use thrust_macros::{ensures, predicate, requires};
use thrust_models::{forall, Model};

#[derive(PartialEq)]
struct One;

impl Model for One {
    type Ty = One;
}

struct NoModel;

struct W<T>(i64, PhantomData<T>);

impl<T: Model> PartialEq for W<T> {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl<T: Model> Model for W<T> {
    type Ty = One;
}

#[predicate]
fn one_value<B: PartialEq>() -> bool {
    forall(|a: B, b: B| a == b)
}

#[requires(true)]
#[ensures(one_value::<W<U>>())]
fn g<U>() {}

fn main() {
    g::<NoModel>();
    assert!(false);
}
