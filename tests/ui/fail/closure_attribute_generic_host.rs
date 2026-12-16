//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// A closure with clause attributes whose parameter is of the host's type parameter `D`, in a
// function without `#[thrust_macros::context]` written: the driver puts it there, as for the
// `closure!` the closure stands for. The closure's `ensures` does not give the host's.
use thrust_macros::{ensures, requires};
use thrust_models::Model;

#[requires(thrust_macros::pre!(f(x)))]
#[ensures(thrust_macros::post!(f(x), result))]
fn apply<T, R, F: Fn(T) -> R>(f: F, x: T) -> R {
    f(x)
}

#[requires(true)]
#[ensures(result == d)]
fn g<D: Copy + Model<Ty: PartialEq>>(d: D) -> D {
    apply(#[thrust_macros::ensures(true)] |x: D| -> D { x }, d)
}

fn main() {
    let r = g(4i64);
    assert!(r == 4);
}
