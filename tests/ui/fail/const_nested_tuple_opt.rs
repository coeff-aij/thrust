//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -C opt-level=3
//@rustc-env: THRUST_OPTIMIZED_MIR=1
fn pick(p: ((i64,), (i64, i64))) -> i64 {
    (p.0).0 + (p.1).1
}
fn main() {
    let s = pick(((1,), (2, 3)));
    assert!(s == 5);
}
