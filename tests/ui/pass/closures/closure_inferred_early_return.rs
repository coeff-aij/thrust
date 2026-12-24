//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// A closure whose types are left out returning early with `return`: the body is moved into a
// labelled block that the clauses follow after a `break`, and the `return` still leaves the
// closure with its value.
#[thrust_macros::requires(thrust_macros::pre!(f(x)))]
#[thrust_macros::ensures(thrust_macros::post!(f(x), result))]
fn apply<F: Fn(i64) -> i64>(x: i64, f: F) -> i64 {
    f(x)
}
fn main() {
    let r = apply(
        7,
        #[thrust_macros::requires(true)]
        #[thrust_macros::ensures((x > 5 && result == 0) || (x <= 5 && result == x + 1))]
        |x| {
            if x > 5 {
                return 0;
            }
            x + 1
        },
    );
    assert!(r == 0);
}
