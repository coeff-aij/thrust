//@error-in-other-file: inconsistent types: got=int
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The place of the first field has the form of the fields of `Range`, not of its model: `v.0.start`
// would be a `u64`.

use std::marker::PhantomData;

use thrust_macros::{ensures, requires};
use thrust_models::Model;

struct Range {
    start: i64,
    end: i64,
}

impl Model for Range {
    type Ty = <i64 as Model>::Ty;
}

#[thrust::trusted]
#[requires(true)]
#[ensures(true)]
fn range() -> Range {
    Range { start: -1, end: 0 }
}

struct V<X>(Range, PhantomData<X>);

impl Model for V<i64> {
    type Ty = ((<u64 as Model>::Ty, <u64 as Model>::Ty), ());
}

#[thrust::callable]
fn make<X>() -> V<X> {
    V(range(), PhantomData)
}

#[requires((*v).0.0 >= 0)]
#[ensures(true)]
fn needs(v: &V<i64>) {}

fn main() {
    let v = make::<i64>();
    needs(&v);
}
