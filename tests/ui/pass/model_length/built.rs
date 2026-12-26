//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The model states an array of two elements, and the vector has two.
use thrust_models::Model;

struct Two([i64; 2]);

struct Items(Vec<i64>);

impl Model for Items {
    type Ty = Two;
}

fn main() {
    let items = Items(vec![1, 2]);
    let n = 1;
    assert!(n > 0);
}
