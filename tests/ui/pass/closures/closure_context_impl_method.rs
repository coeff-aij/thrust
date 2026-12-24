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

struct S<T>(T);

// m has no contract, so it is analyzed at main's instance (T = bool, U = i64).
// The closure's formula function re-declares `m`'s `U` before the impl's `T`, the reverse of rustc's
// order, so its arguments are matched by name: `x` is an `i64` here, not a `bool`.
impl<T: Model> S<T> {
    fn m<U: Copy + Model<Ty: PartialEq>>(_t: T, u: U) -> U {
        apply(
            #[ensures(result == x)]
            |x: U| -> U { x }, u)
    }
}

fn main() {
    let r = S::<bool>::m(true, 5i64);
    assert!(r == 5);
}
