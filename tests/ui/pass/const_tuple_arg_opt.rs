//@check-pass
//@compile-flags: -C debug-assertions=off -C opt-level=3
//@rustc-env: THRUST_OPTIMIZED_MIR=1
fn sum(p: (i64, i64)) -> i64 {
    p.0 + p.1
}
fn main() {
    let s = sum((1, 2));
    assert!(s == 3);
}
