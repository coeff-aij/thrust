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

// Under `#[thrust_macros::context]` a `closure!` written in another `closure!`'s body sees the
// function's generics too: the inner closure's parameter is of the generic type `D`.
#[requires(true)]
#[ensures(result == d)]
fn g<D: Copy + Model<Ty: PartialEq>>(d: D) -> D {
    apply(
        thrust_macros::closure!(ensures(result == x), |x: D| -> D {
            apply(thrust_macros::closure!(ensures(result == y), |y: D| -> D { y }), x)
        }),
        d,
    )
}

fn main() {
    let r = g(4i64);
    assert!(r == 4);
}
