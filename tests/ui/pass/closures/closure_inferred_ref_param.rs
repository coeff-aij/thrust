//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// A closure contract on a `&i32` parameter whose type, and the result type, are left to
// inference from the bound of `apply`.
#[thrust_macros::requires(thrust_macros::pre!(f(x)))]
#[thrust_macros::ensures(thrust_macros::post!(f(x), result))]
fn apply<F: Fn(&i32) -> i32>(x: &i32, f: F) -> i32 {
    f(x)
}

fn main() {
    let r = apply(
        &3,
        #[thrust_macros::requires(*x > 0)]
        #[thrust_macros::ensures(result == *x + 1)]
        |x| *x + 1,
    );
    assert!(r == 4);
}
