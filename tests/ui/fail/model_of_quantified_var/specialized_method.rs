//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A dead_code -A unused_variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The method that `is_unit` calls has another body at `NoModel`, and no function is trusted.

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

trait IsUnit: Sized {
    #[requires(true)]
    #[ensures(result == forall(|a: W<Self>, b: W<Self>| a == b))]
    fn get() -> bool;
}

impl<T> IsUnit for T {
    default fn get() -> bool {
        true
    }
}

impl IsUnit for NoModel {
    fn get() -> bool {
        false
    }
}

#[requires(true)]
#[ensures(result == forall(|a: W<T>, b: W<T>| a == b))]
fn is_unit<T>() -> bool {
    <T as IsUnit>::get()
}

#[requires(true)]
#[ensures(result == true)]
fn g<U>() -> bool {
    is_unit::<U>()
}

fn main() {
    let r = g::<NoModel>();
    assert!(r);
}
