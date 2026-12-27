//@check-pass
//@compile-flags: -C debug-assertions=off -A dead_code -A unused_variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A generic predicate is called at the type of a value, which has another model at `NoModel`.

use std::marker::PhantomData;

use thrust_macros::{ensures, predicate, requires};
use thrust_models::{model::Int, Model};

#[derive(PartialEq)]
struct One;

impl Model for One {
    type Ty = One;
}

struct NoModel;

struct Two<T>(i64, i64, PhantomData<T>);

impl<T: Model> Model for Two<T> {
    type Ty = Int;
}

#[thrust::trusted]
#[requires(true)]
#[ensures(true)]
fn two<T>() -> Two<T> {
    Two(1, 2, PhantomData)
}

#[predicate]
fn is_itself<S>(s: S) -> bool {
    true
}

#[requires(true)]
#[ensures(is_itself::<Two<T>>(*s))]
fn keep<T>(s: &Two<T>) {}

fn main() {
    keep(&two::<i64>());
    keep(&two::<NoModel>());
}
