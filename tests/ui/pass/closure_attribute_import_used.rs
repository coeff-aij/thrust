//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// `ensures` and `requires` are imported, and used only as the attributes of a closure, where the
// expansion of the first attribute takes the second: neither import is reported as unused.
#![deny(unused_imports)]
use thrust_macros::{ensures, requires};

#[thrust_macros::requires(thrust_macros::pre!(f(x)))]
#[thrust_macros::ensures(thrust_macros::post!(f(x), result))]
fn apply<T, R, F: Fn(T) -> R>(f: F, x: T) -> R {
    f(x)
}

fn main() {
    let r = apply(#[requires(true)] #[ensures(result == x)] |x: i64| -> i64 { x }, 4);
    assert!(r == 4);
}
