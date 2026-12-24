//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60
use thrust_macros::{ensures, requires};
use thrust_models::{forall, model::Int};
// `map` calls its closure on each item `sum` takes, where its precondition holds; the closure
// is run by std's `sum`, through the `Map` it is handed over in.
#[requires(forall(|i: Int| 0 <= i && i < (*v).len() ==> (*v)[i] < 10))]
#[ensures(true)]
fn small(v: &[u64]) -> usize {
    v.iter().map(|w| { assert!(*w < 10); 1usize }).sum()
}

fn main() {}
