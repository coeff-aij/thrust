//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
// The evaluation of an element of `vec![..]` is checked: `half` panics on 7.

fn half(x: i64) -> i64 {
    assert!(x % 2 == 0);
    x / 2
}

fn main() {
    let _v = vec![1, half(7)];
}
