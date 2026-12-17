//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_VERIFY_ONLY=selected,unselected
// Inside `THRUST_VERIFY_ONLY`, `unselected`, which no other code names, is checked for every
// argument: `x` may be 10 or more.

pub fn selected(x: i64) -> i64 {
    x
}

pub fn unselected(x: i64) -> i64 {
    assert!(x < 10);
    x
}

#[thrust::ignored]
pub fn opted_out(x: i64) -> i64 {
    assert!(x < 10);
    x
}

fn main() {}
