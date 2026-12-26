//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `go` takes `Runs::run` to accept every argument, so the `run` of the closure is checked, which
// calls it: a closure of a trusted function has no contract to check the call against.

use thrust_macros::{ensures, requires};

trait Runs {
    fn run(&self);
}

impl<F: Fn() -> i64> Runs for F {
    fn run(&self) {
        self();
    }
}

#[thrust::callable]
fn go<R: Runs>(r: R) {
    r.run();
}

#[thrust::trusted]
#[requires(true)]
#[ensures(true)]
fn start() {
    go(|| 1); //~ ERROR: a closure of a body Thrust does not analyze
}

fn main() {
    start();
}
