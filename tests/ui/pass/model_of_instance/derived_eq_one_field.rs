//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The derived `==` is analyzed where the model of the instance is that of its one field.

use thrust_macros::{ensures, requires};
use thrust_models::Model;

#[derive(PartialEq)]
struct Id<X>(X);

impl Model for Id<i64> {
    type Ty = <i64 as Model>::Ty;
}

#[requires(true)]
#[ensures(result == (*x == *y))]
fn same(x: &Id<i64>, y: &Id<i64>) -> bool {
    *x == *y
}

fn main() {}
