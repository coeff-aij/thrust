//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

use thrust_macros::{ensures, requires};
use thrust_models::forall;

pub enum Tag<T> {
    A(T),
    B,
}

#[requires(true)]
#[ensures(forall(|_t: Tag<i64>| result > x))]
fn succ(x: i32) -> i32 {
    x + 1
}

fn main() {}
