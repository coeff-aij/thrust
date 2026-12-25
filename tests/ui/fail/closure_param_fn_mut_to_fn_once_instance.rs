//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The contract of a function that hands its `FnMut` parameter to an `FnOnce`-bounded one, used at a
// closure that writes a captured variable.
use thrust_macros::{ensures, requires};
use thrust_models::{forall, model::Closure};

#[requires(thrust_macros::pre!(g()))]
#[ensures(thrust_macros::post!(g(), result))]
fn call_once<G: FnOnce() -> i64>(g: G) -> i64 {
    g()
}

#[requires(forall(|c: Closure<F>| thrust_macros::pre!(c())))]
#[ensures(thrust_macros::post!(f(), result))]
fn consume<F: FnMut() -> i64>(f: F) -> i64 {
    call_once(f)
}

fn main() {
    let mut n: i64 = 1;
    let r = consume(|| {
        n = 5;
        n
    });
    assert!(r == 5 && n == 1);
}
