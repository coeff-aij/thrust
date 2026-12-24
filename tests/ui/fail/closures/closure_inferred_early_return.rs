//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// The pass twin with an `ensures` that ignores the early `return`, and the assertion it gives.
#[thrust_macros::requires(thrust_macros::pre!(f(x)))]
#[thrust_macros::ensures(thrust_macros::post!(f(x), result))]
fn apply<F: Fn(i64) -> i64>(x: i64, f: F) -> i64 {
    f(x)
}
fn main() {
    let r = apply(
        7,
        #[thrust_macros::requires(true)]
        #[thrust_macros::ensures(result == x + 1)]
        |x| {
            if x > 5 {
                return 0;
            }
            x + 1
        },
    );
    assert!(r == 8);
}
