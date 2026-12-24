//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// `closure_captures.rs` with the parameter and result types left to inference: a restated
// capture keeps its type.
#[thrust_macros::requires(thrust_macros::pre!(f(x)))]
#[thrust_macros::ensures(thrust_macros::post!(f(x), result))]
fn apply<F: FnOnce(i32) -> i32>(x: i32, f: F) -> i32 {
    f(x)
}

fn main() {
    let n = 5;
    let f =
        #[thrust_macros::captures(n: i32)]
        #[thrust_macros::requires(x > n)]
        #[thrust_macros::ensures(result == x + n)]
        |x| x + n;
    let r = apply(7, f);
    assert!(r == 12);
}
