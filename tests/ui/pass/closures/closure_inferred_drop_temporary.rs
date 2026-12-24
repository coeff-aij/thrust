//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// A body whose tail drops a temporary `Box` and whose block drops a local one. The omitted-type
// form returns the body with `return`, whose operand drops its temporaries in the order a tail
// expression does (after the locals in edition 2021, before them in 2024).
#[thrust_macros::requires(thrust_macros::pre!(f(x)))]
#[thrust_macros::ensures(thrust_macros::post!(f(x), result))]
fn apply<F: FnOnce(i32) -> i32>(x: i32, f: F) -> i32 {
    f(x)
}

fn main() {
    let f =
        #[thrust_macros::ensures(result == x + 1)]
        |x| {
        let y = Box::new(x);
        *Box::new(*y) + 1
    };
    let r = apply(3, f);
    assert!(r == 4);
}
