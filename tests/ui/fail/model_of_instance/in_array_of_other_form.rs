//@error-in-other-file: inconsistent types
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The element is built from the fields, and the model of the instance has another form.

use std::marker::PhantomData;

use thrust_macros::{ensures, requires};
use thrust_models::Model;

struct Id<X>(i64, bool, PhantomData<X>);

impl Model for Id<i64> {
    type Ty = <u64 as Model>::Ty;
}

#[requires(*id >= 0)]
#[ensures(true)]
fn needs(id: &Id<i64>) {}

#[thrust::callable]
fn one<X>() -> [Id<X>; 1] {
    [Id(-1, true, PhantomData)]
}

fn main() {
    needs(&one()[0]);
}
