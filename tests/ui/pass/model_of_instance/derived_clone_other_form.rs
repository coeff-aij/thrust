//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The clone copies the fields of the original, so it has the same model, whatever that is.

use thrust_macros::{ensures, requires};
use thrust_models::Model;

#[derive(Clone)]
struct Ring<X>(X, usize);

impl Model for Ring<i64> {
    type Ty = <Vec<i64> as Model>::Ty;
}

#[requires((*ring).len() == n)]
#[ensures(true)]
fn needs(ring: &Ring<i64>, n: usize) {}

#[requires((*ring).len() == n)]
#[ensures(true)]
fn clone(ring: &Ring<i64>, n: usize) {
    let copy = ring.clone();
    needs(&copy, n);
}

fn main() {}
