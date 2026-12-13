//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60
use thrust_macros::{closure, ensures, requires};
use thrust_models::Model;
// A closure passed straight to `call`, whose `F: FnMut` bound makes it `FnMut` although its body
// only reads `dl`, holds `dl` behind a `&mut`.
struct D {
    a: i64,
    b: i64,
}

impl Model for D {
    type Ty = D;
}

#[requires(d.b >= 0)]
#[ensures(true)]
fn avail(x: &i64, d: &D) -> i64 {
    *x + d.a
}

#[requires(thrust_macros::pre!(f(&x)))]
#[ensures(true)]
fn call<F: FnMut(&i64) -> i64>(x: i64, mut f: F) -> i64 {
    f(&x)
}

fn main() {
    let d = D { a: 3, b: -1 };
    let dl = &d;
    call(
        3,
        closure!(
            captures(dl: &mut &D),
            requires((**dl).b >= 0),
            ensures(true),
            |x: &i64| -> i64 { avail(x, dl) },
        ),
    );
}
