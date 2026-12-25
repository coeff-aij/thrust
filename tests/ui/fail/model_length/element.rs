//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// As `built.rs`, with the struct taken out of an array.
use thrust_models::Model;

struct Two([i64; 2]);

struct Items(Vec<i64>);

impl Model for Items {
    type Ty = Two;
}

fn main() {
    let [items] = [Items(Vec::new())];
    assert!(false);
}
