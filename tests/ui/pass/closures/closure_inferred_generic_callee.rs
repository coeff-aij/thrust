//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// A closure passed to a generic function: its parameter type comes from the bound
// `F: Fn(&T) -> bool` at `T = i32`.
#[thrust_macros::context]
#[thrust_macros::requires(thrust_macros::pre!(f(x)))]
#[thrust_macros::ensures(thrust_macros::post!(f(x), result))]
fn apply<T, F: Fn(&T) -> bool>(f: F, x: &T) -> bool {
    f(x)
}

fn main() {
    let r = apply(
        #[thrust_macros::requires(*x > 0)]
        #[thrust_macros::ensures(result == (*x > 1))]
        |x| *x > 1,
        &2,
    );
    assert!(r);
}
