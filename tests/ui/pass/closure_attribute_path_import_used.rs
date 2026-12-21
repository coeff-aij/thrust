//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// `thrust_macros` is imported as a module and its attributes are written by path on a closure:
// the import is not reported as unused.
#![deny(unused_imports)]
use thrust_macros;

#[thrust_macros::requires(thrust_macros::pre!(f(x)))]
#[thrust_macros::ensures(thrust_macros::post!(f(x), result))]
fn apply<T, R, F: Fn(T) -> R>(f: F, x: T) -> R {
    f(x)
}

fn main() {
    let r = apply(
        #[thrust_macros::requires(true)]
        #[thrust_macros::ensures(result == x)]
        |x: i64| -> i64 { x },
        4,
    );
    assert!(r == 4);
}
