//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
// A `#[thrust::callable]` block, hoisted under `#[thrust_macros::context]`: its body is checked
// under `requires(true)`, not only for the `n` it runs with here, and after it nothing is known
// of its value; `n`, which it does not change, keeps its facts. The body panics where `n <= 0`.
use thrust_macros::context;

#[context]
fn main() {
    let n = 5;
    let m = n;
    let _ = thrust_macros::block_contract!(
        #[thrust::callable]
        |n: i64| -> i64
        {
            assert!(n > 0);
            n
        }
    );
    assert!(m == n);
}
