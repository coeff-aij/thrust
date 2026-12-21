//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// A closure, whose type cannot be written, is a parameter of a type parameter the block declares
// with its `Fn` bound: the copy is generic over it, instantiated at the variable's type. `n` keeps
// its value, and `f` is not touched.
fn main() {
    let n = 5i64;
    let f =
        #[thrust_macros::requires(true)]
        #[thrust_macros::ensures(result == x + 1)]
        |x: i64| -> i64 { x + 1 };
    let y =
        #[thrust_macros::requires(n == 5)]
        #[thrust_macros::ensures(result == n + 1)]
        thrust_macros::block_contract!(<F: Fn(i64) -> i64> |n: i64, f: F| -> i64 { n + 1 });
    assert!(y == 6);
    assert!(f(n) == 6);
}
