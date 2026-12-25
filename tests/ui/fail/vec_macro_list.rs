//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// `vec![a, b]` builds its box in place, without a call of `Box::new`; the elements are evaluated
// between the allocation and the box's initialization.

fn half(x: i64) -> i64 {
    assert!(x % 2 == 0);
    x / 2
}

fn main() {
    let v = vec![1, half(14)];
    assert!(v.len() == 2);
    assert!(v[1] == 8);
    let nested = vec![vec![1, 2, 3], vec![]];
    assert!(nested[0].len() == 3 && nested[1].len() == 0);
}
