//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
// `#[thrust::trusted]` on a closure with clause attributes stays on the expanded closure, as an
// attribute on a closure does: its body is not analyzed and its contract is assumed at a call,
// so `f(1) == 1` does not follow.
fn main() {
    let f = #[thrust::trusted]
    #[thrust_macros::requires(true)]
    #[thrust_macros::ensures(result == 7)]
    |x: i64| -> i64 { x };
    assert!(f(1) == 1);
}
