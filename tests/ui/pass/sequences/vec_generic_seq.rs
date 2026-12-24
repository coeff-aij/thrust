//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

use thrust_macros::{ensures, requires};
#[requires(true)]
#[ensures(result.len() == n)]
fn repeat<T: Clone>(e: T, n: usize) -> Vec<T> {
    vec![e; n]
}

fn main() {
    let v = repeat(7i32, 3);
    assert!(v.len() == 3);
}
