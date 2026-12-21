//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// A closure with clause attributes inside the arguments of `assert_eq!`, whose parameter is of the
// type parameter `D` of the enclosing `impl`: the driver puts the context on the impl. The
// closure's `ensures` does not give `result == 7`, so the assertion is not proved.
use thrust_macros::{ensures, requires};
use thrust_models::Model;

#[requires(thrust_macros::pre!(f(x)))]
#[ensures(thrust_macros::post!(f(x), result))]
fn apply<T, R, F: Fn(T) -> R>(f: F, x: T) -> R {
    f(x)
}

struct S<D>(D);

impl<D: Copy + Model<Ty: PartialEq>> S<D> {
    fn in_assert_eq(&self, d: D) {
        assert_eq!(apply(#[ensures(true)] |_x: D| -> usize { 7 }, d), 7usize);
    }
}

fn main() {
    S(0i64).in_assert_eq(4);
}
