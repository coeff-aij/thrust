//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The model of the unsized struct states an array of two elements, and it has one.
use thrust_models::Model;

struct Two([i64; 2]);

struct Items<X: ?Sized>(X);

impl Model for Items<[i64]> {
    type Ty = Two;
}

fn main() {
    let array = Items([1]);
    let slice: &Items<[i64]> = &array;
    assert!(false);
}
