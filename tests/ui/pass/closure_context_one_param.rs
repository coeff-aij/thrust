//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_macros::{ensures, requires};
use thrust_models::Model;
#[requires(thrust_macros::pre!(f(x)))]
#[ensures(thrust_macros::post!(f(x), result))]
fn apply<T, R, F: Fn(T) -> R>(f: F, x: T) -> R {
    f(x)
}

// A `closure!` clause naming the enclosing function's only type parameter.
#[requires(true)]
#[ensures(result == d)]
fn g<D: Copy + Model<Ty: PartialEq>>(d: D) -> D {
    apply(thrust_macros::closure!(ensures(result == x), |x: D| -> D { x }), d)
}

fn main() {
    let r = g(4i64);
    assert!(r == 4);
}
