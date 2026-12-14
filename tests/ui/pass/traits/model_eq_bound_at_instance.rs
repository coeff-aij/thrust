//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `ModelEq` has no impls, so `same` cannot state it: Thrust assumes it of `T` when `same` is
// verified generically and checks it at each instance, here `i64`, whose `==` compares models.
use thrust_macros::{ensures, requires};
use thrust_models::Model;

#[requires(true)]
#[ensures(true)]
fn same<T: PartialEq + Model>(a: Option<T>, b: Option<T>) -> bool {
    a == b
}

fn main() {
    let _ = same(Some(1i64), Some(1i64));
}
