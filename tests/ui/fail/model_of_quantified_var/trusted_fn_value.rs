//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A dead_code -A unused_variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// As in `trusted_callee.rs`, but the function is called by one without a contract, which takes it
// as a value.

use std::any::type_name;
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

// Whether `W<T>` has one value.
#[thrust::trusted]
#[requires(true)]
#[ensures(result == forall(|a: W<T>, b: W<T>| a == b))]
fn is_unit<T>() -> bool {
    !type_name::<T>().ends_with("NoModel")
}

fn call<F: Fn() -> bool>(f: F) -> bool {
    f()
}

#[requires(true)]
#[ensures(result == true)]
fn g<U>() -> bool {
    call(is_unit::<U>)
}

fn main() {
    let r = g::<NoModel>();
    assert!(r);
}
