//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `Set::set` has no contract, so the contract of `go` holds where the impl of `Set` accepts every
// argument. Only a trusted function calls `go` at `i64`, whose `set` does not.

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

#[requires(true)]
#[ensures(true)]
fn go<T: Model + Set>(t: T) {
    t.set()
}

#[thrust::trusted]
#[requires(true)]
#[ensures(true)]
fn start() {
    go(1i64)
}

fn main() {
    start()
}
