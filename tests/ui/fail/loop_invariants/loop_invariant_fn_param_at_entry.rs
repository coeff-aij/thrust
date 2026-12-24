//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_macros::{context, ensures, requires};
use thrust_models::FnParam;
#[requires(true)]
#[ensures(result.len() == v.len() + 2)]
#[context]
fn push_two(v: Vec<i64>) -> Vec<i64> {
    let mut w = v;
    let mut i = 0_i64;
    while i < 2 {
        thrust_macros::invariant!(|i: i64, w: Vec<i64>, v: FnParam<Vec<i64>>|
            w.len() == v.at_entry().len() + i && i <= 2);
        w.push(i);
        w.push(i);
        i += 1;
    }
    w
}

fn main() {
    let v = push_two(Vec::new());
    assert!(v.len() == 2);
}
