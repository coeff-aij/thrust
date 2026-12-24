//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_macros::{ensures, requires};
use thrust_models::Model;
struct W<C>(C);

impl<C> Model for W<C> {
    type Ty = Self;
}

#[requires(n >= 0)]
#[ensures(result >= 1)]
fn g(w: &W<impl Clone>, n: i64) -> i64 {
    if n >= 0 {
        n
    } else {
        0
    }
}

fn main() {
    let w = W(1i32);
    assert!(g(&w, 0) >= 1);
}
