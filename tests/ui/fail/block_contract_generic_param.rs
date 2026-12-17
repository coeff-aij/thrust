//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// The block calls `f` at `n == 5`, which the closure's `requires(x > 5)` does not allow.
fn main() {
    let n = 5i64;
    let f =
        #[thrust_macros::requires(x > 5)]
        #[thrust_macros::ensures(result == x + 1)]
        |x: i64| -> i64 { x + 1 };
    let y =
        #[thrust_macros::requires(n == 5)]
        #[thrust_macros::ensures(true)]
        thrust_macros::block_contract!(<F: Fn(i64) -> i64> |n: i64, f: F| -> i64 { f(n) });
    let _ = y;
}
