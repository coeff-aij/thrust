//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60
use thrust_macros::{closure, ensures, requires};
use thrust_models::Model;
// The key's precondition reads what the closure captures, so it holds in the states the closure
// reaches from the one passed, not in every state. The `F: FnMut` bound makes the closure `FnMut`,
// which holds `dl` behind a `&mut`.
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

fn main() {
    let d = D { a: 3, b: -1 };
    let dl = &d;
    let a: Option<i64> = Some(3);
    let m = a.into_iter().max_by_key(closure!(
        captures(dl: &mut &D),
        requires((**dl).b >= 0),
        ensures(true),
        |x: &i64| -> i64 { avail(x, dl) },
    ));
    let _ = m;
}
