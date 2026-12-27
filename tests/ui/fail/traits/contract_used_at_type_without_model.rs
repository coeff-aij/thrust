//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// What the contract of `go` rests on is checked where a trusted function runs it at a type that
// has no `Model`, too: the `set` of the other argument does not accept every argument.

use thrust_macros::{ensures, requires};
use thrust_models::Model;

trait Set {
    fn set(&self);
}

impl Set for i64 {
    fn set(&self) {
        assert!(*self > 5);
    }
}

#[thrust::callable]
fn go<T, U: Model + Set>(t: T, u: U) {
    u.set();
}

#[thrust::trusted]
#[requires(true)]
#[ensures(true)]
fn start() {
    go(1.5f64, 1i64);
}

fn main() {
    start();
}
