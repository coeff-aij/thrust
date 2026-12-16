//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
// A `#[thrust::callable]` block, the attribute alone on the call written as a statement: its body
// is checked under `requires(true)`, not only for the `n` it runs with here; `n`, which it does
// not change, keeps its facts. The body panics where `n <= 0`.
fn main() {
    let n = 5;
    let m = n;
    #[thrust::callable]
    thrust_macros::block_contract!(|n: i64| {
        assert!(n > 0);
    });
    assert!(m == n);
}
