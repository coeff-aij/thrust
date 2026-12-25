//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// As `built.rs`, with the vector and the array behind a `&mut`.
use thrust_models::Model;

struct Two<'a>(&'a mut [i64; 2]);

struct Items<'a>(&'a mut Vec<i64>);

impl<'a> Model for Items<'a> {
    type Ty = Two<'a>;
}

fn main() {
    let mut vector = Vec::new();
    let items = Items(&mut vector);
    assert!(false);
}
