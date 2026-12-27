//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// Over `X` the field is a tuple itself, so the value has another form there than the `u64` it is
// at `X = i64`.

use thrust_macros::{ensures, requires};
use thrust_models::Model;

struct Inner<X>(X);

impl Model for Inner<i64> {
    type Ty = <i64 as Model>::Ty;
}

struct Id<X>(Inner<X>);

impl Model for Id<i64> {
    type Ty = <u64 as Model>::Ty;
}

#[thrust::callable]
fn make<X>(x: X) -> Id<X> {
    Id(Inner(x))
}

#[requires(*v >= 0)]
#[ensures(true)]
fn needs(v: &Id<i64>) {}

fn main() {
    let id = make(-1i64);
    needs(&id);
}
