//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_macros::{context, ensures, requires};
use thrust_models::Model;
#[requires(thrust_macros::pre!(f(x)))]
#[ensures(thrust_macros::post!(f(x), result))]
fn apply<T, R, F: Fn(T) -> R>(f: F, x: T) -> R {
    f(x)
}

// `pass/closures/closure_attribute_context.rs` with a wrong attribute-form postcondition: `result
// != x` does not give `g`'s `result == d`.
#[context]
#[requires(true)]
#[ensures(result == d)]
fn g<A: Model, B: Model, C: Model, D: Copy + Model<Ty: PartialEq>>(_a: A, _b: B, _c: C, d: D) -> D {
    apply(#[ensures(result != x)] |x: D| -> D { x }, d)
}

fn main() {
    let r = g(1i64, 2i64, 3i64, 4i64);
    assert!(r == 4);
}
