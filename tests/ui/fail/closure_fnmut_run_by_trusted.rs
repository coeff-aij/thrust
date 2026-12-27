//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `main` calls `go` at a closure of its own, a trusted function at another. The contract of `go`
// has to hold for each of them, and it states nothing of what `f` returns.

use thrust_macros::{ensures, requires};

#[requires(true)]
#[ensures(true)]
fn go<F: FnMut(i64) -> i64>(mut f: F) {
    let r = f(1);
    assert!(r > 0);
}

#[thrust::trusted]
#[requires(true)]
#[ensures(true)]
fn start() {
    go(|_x| -5)
}

fn main() {
    go(|_x| 3);
    start()
}
