//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// A closure with clause attributes whose parameter is of the type parameter `D` of the enclosing
// `impl`, in a method without specification attributes and no `#[thrust_macros::context]`
// written: the driver puts the context on the impl. The closure's `ensures` does not give `r == 4`.
use thrust_macros::{ensures, requires};
use thrust_models::Model;

#[requires(thrust_macros::pre!(f(x)))]
#[ensures(thrust_macros::post!(f(x), result))]
fn apply<T, R, F: Fn(T) -> R>(f: F, x: T) -> R {
    f(x)
}

struct S<D>(D);

impl<D: Copy + Model<Ty: PartialEq>> S<D> {
    fn get(&self, d: D) -> D {
        apply(#[thrust_macros::ensures(true)] |x: D| -> D { x }, d)
    }
}

fn main() {
    let r = S(0i64).get(4);
    assert!(r == 4);
}
