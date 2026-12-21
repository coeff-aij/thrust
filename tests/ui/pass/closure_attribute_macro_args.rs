//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// A closure with clause attributes inside the arguments of `assert_eq!` and `assert!`, whose
// parameter is of the type parameter `D` of the enclosing `impl`, in methods without specification
// attributes and no `#[thrust_macros::context]` written: the driver reads the arguments of a macro
// call as expressions and puts the context on the impl, as for a closure outside a macro.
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
        assert_eq!(apply(#[ensures(result == 7)] |_x: D| -> usize { 7 }, d), 7usize);
    }

    fn in_assert(&self, d: D) {
        assert!(apply(#[ensures(result == 7)] |_x: D| -> usize { 7 }, d) == 7);
    }
}

fn main() {
    S(0i64).in_assert_eq(4);
    S(0i64).in_assert(4);
}
