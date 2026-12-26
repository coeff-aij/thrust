//@error-in-other-file: inconsistent types: got=
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// Every trusted contract holds, but not that the model, the sum of the fields, is a `u64`.

use thrust_macros::{ensures, requires};
use thrust_models::Model;

struct Pair<X>(X, i64);

impl Model for Pair<i64> {
    type Ty = <u64 as Model>::Ty;
}

#[thrust::trusted]
#[requires(true)]
#[ensures(result == *pair)]
fn sum(pair: &Pair<i64>) -> i64 {
    pair.0 + pair.1
}

#[thrust::callable]
fn make<X>(x: X) -> Pair<X> {
    Pair(x, 0)
}

fn main() {
    assert!(sum(&make(-1i64)) >= 0);
}
