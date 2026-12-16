//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// A closure, whose type cannot be written, is a parameter of a type parameter the block declares
// with its `Fn` bound: the copy is generic over it, instantiated at the variable's type. `n` keeps
// its value, and `f` is not touched.
use thrust_macros::{block_contract, closure};
fn main() {
    let n = 5i64;
    let f = closure!(
        requires(true),
        ensures(result == x + 1),
        |x: i64| -> i64 { x + 1 },
    );
    let y = block_contract!(
        <F: Fn(i64) -> i64> |n: i64, f: F| -> i64
        requires(n == 5),
        ensures(result == n + 1),
        { n + 1 }
    );
    assert!(y == 6);
    assert!(f(n) == 6);
}
