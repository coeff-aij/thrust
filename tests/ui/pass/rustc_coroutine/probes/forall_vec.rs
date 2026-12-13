//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

use thrust_macros::{context, ensures, requires};
use thrust_models::model::Int;
use thrust_models::forall;

#[requires((*v).len() > 0)]
#[requires(forall(|i: Int| (0 <= i && i < (*v).len()) ==> (*v)[i] >= 0))]
#[ensures(true)]
#[context]
fn test(v: &Vec<i64>) {
    assert!(v[0] >= 0);
}

fn main() {
    let mut v = Vec::new();
    v.push(1_i64);
    v.push(2);
    v.push(3);
    test(&v);
}
