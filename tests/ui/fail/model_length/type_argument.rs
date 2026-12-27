//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// As `built.rs`, with the model the struct itself at another type argument.
use thrust_models::Model;

struct Items<X>(X);

impl Model for Items<Vec<i64>> {
    type Ty = Items<[i64; 2]>;
}

fn main() {
    let items: Items<Vec<i64>> = Items(Vec::new());
    assert!(false);
}
