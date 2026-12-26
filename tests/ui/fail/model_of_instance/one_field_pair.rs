//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// As `one_field.rs`, where the one field is a pair: its first component is that of the model.

use thrust_macros::{ensures, requires};
use thrust_models::Model;

struct Id<X>(X);

impl Model for Id<i64> {
    type Ty = <u64 as Model>::Ty;
}

impl Model for Id<(i64, bool)> {
    type Ty = (<u64 as Model>::Ty, <bool as Model>::Ty);
}

#[thrust::callable]
fn make<X>(x: X) -> Id<X> {
    Id(x)
}

#[requires((*v).0 >= 0)]
#[ensures(true)]
fn needs(v: &Id<(i64, bool)>) {}

fn main() {
    let id = make((-1i64, true));
    needs(&id);
}
