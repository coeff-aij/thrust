//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// As `built.rs`, with a struct built in each run of a loop.
use thrust_models::Model;

struct Two([i64; 2]);

struct Items(Vec<i64>);

impl Model for Items {
    type Ty = Two;
}

fn main() {
    let mut items = Items(Vec::new());
    let mut i = 0;
    while i < 2 {
        items = Items(vec![i, i]);
        i += 1;
    }
    assert!(i >= 2 && false);
}
