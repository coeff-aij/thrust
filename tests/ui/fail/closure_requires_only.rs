//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// `-1` violates the declared precondition `x > 0`. Were the precondition inferred
// instead, it would be weak enough to admit the call.
use thrust_macros::{closure, ensures, requires};
#[requires(thrust_macros::pre!(f(x)))]
#[ensures(thrust_macros::post!(f(x), result))]
fn apply<F: FnOnce(i32) -> i32>(x: i32, f: F) -> i32 {
    f(x)
}

fn main() {
    let f = closure!(
        requires(x > 0),
        |x: i32| -> i32 { x + 1 },
    );
    let r = apply(-1, f);
    assert!(r == 0);
}
