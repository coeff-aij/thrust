//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// A closure in a generic function, in a crate where no type has a `Model` for some of its instances only.

use thrust_macros::{ensures, requires};
use thrust_models::Model;

#[requires(true)]
#[ensures(true)]
fn any<X: Model>(x: Option<X>) -> bool {
    x.map(|_: X| true).is_some()
}

fn main() {
    any(Some(1));
}
