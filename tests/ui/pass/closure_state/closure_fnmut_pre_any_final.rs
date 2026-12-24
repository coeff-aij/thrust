//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60
use thrust_macros::{ensures, requires};
use thrust_models::{forall, model::{Closure, UInt}};
// As the fail twin, with a closure that changes its state on every call and has no `assert!`.
#[thrust::trusted]
#[requires(forall(|c: Closure<F>, x: UInt| thrust_macros::pre!(c(x))))]
#[ensures(true)]
fn twice<F: FnMut(u64) -> u64>(mut f: F) { f(1); f(1); }
fn main() {
    let mut n = 0u64;
    twice(|_x: u64| { n += 1; 0 });
}
