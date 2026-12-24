//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -C opt-level=3
//@rustc-env: THRUST_OPTIMIZED_MIR=1
fn main() {
    let f = |x: i64| x + 1;
    let y = f(1);
    assert!(y == 3);
}
