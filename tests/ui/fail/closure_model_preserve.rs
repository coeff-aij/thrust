//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_macros::{ensures, requires};
use thrust_models::{forall, model::Closure};

// The result is the state of `f` after the call, related to the given one by `hist_inv!`.
#[requires(forall(|c: Closure<F>| thrust_macros::pre!(c())))]
#[ensures(thrust_macros::hist_inv!(f, result))]
fn call<F: FnMut() -> i32>(mut f: F) -> F {
    f();
    f
}

fn main() {
    let mut x = 1;
    let mut f = call(|| {
        let y = x;
        x += 1;
        y
    });
    assert!(f() == 2);
}
