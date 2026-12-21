//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

use thrust_macros::{context, ensures, requires};
#[requires((*v).len() > 0)]
#[requires((*v)[0].len() > 0)]
#[ensures(true)]
#[context]
fn test(v: &Vec<Vec<i64>>) {
    assert!(v[0][0] >= 0);
}

fn main() {
    let mut inner = Vec::new();
    inner.push(1_i64);
    inner.push(2);
    let mut v = Vec::new();
    v.push(inner);
    test(&v);
}
