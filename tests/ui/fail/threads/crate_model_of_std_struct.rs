//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::cmp::Reverse;
use std::num::Wrapping;
use thrust_models::model::Int;
use thrust_models::Model;

// The model of `Wrapping<i32>`, not of a `Wrapping<Pair>`.
impl<T: Model<Ty = Int>> Model for Wrapping<T> {
    type Ty = Int;
}

// Not the model of `Reverse<Pair>` either.
impl Model for Reverse<i32> {
    type Ty = ();
}

struct Pair(i64, bool);

fn main() {
    let a = Wrapping(Pair(1, true));
    let b = Reverse(Pair(2, false));
    assert!(a.0 .0 > b.0 .0 && a.0 .1 && !b.0 .1);
}
