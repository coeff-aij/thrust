//@check-pass
//@compile-flags: -C debug-assertions=off -A dead_code -A unused_variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `W<U>` is only in a marker and `S<U>` has one model for every `U`, so the formulas hold at each instance.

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

struct WithMarker<T>(i64, PhantomData<fn(&W<T>)>);

struct S<T>(W<T>);

impl<T> PartialEq for S<T> {
    #[thrust::trusted]
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl<T> Model for S<T> {
    type Ty = Int;
}

#[requires(true)]
#[ensures(forall(|a: WithMarker<U>| a.0 == a.0) && forall(|b: S<U>| b == b))]
fn g<U>() {}

fn main() {
    g::<NoModel>();
}
