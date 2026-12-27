//@check-pass
//@compile-flags: -C debug-assertions=off -A dead_code -A unused_variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `W<X>` has at `X = One` the model that `g` is proved with.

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

#[requires(true)]
#[ensures(result == true)]
fn g<U>() -> bool {
    is_unit::<U>()
}

fn main() {
    let r = g::<One>();
    assert!(r);
}
