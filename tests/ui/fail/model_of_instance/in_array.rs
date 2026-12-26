//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The elements of an array are values of the instance, whose model has a `u64` for the `i64`.

use std::marker::PhantomData;

use thrust_macros::{ensures, requires};
use thrust_models::Model;

#[derive(Clone, Copy)]
struct Id<X>(i64, PhantomData<X>);

impl Model for Id<i64> {
    type Ty = (<u64 as Model>::Ty, ());
}

#[requires((*id).0 >= 0)]
#[ensures(true)]
fn needs(id: &Id<i64>) {}

#[thrust::callable]
fn one<X>() -> [Id<X>; 1] {
    [Id(-1, PhantomData)]
}

#[thrust::callable]
fn two<X: Copy>() -> [Id<X>; 2] {
    let id = Id(-1, PhantomData);
    [id; 2]
}

fn main() {
    needs(&one()[0]);
    needs(&two()[1]);
}
