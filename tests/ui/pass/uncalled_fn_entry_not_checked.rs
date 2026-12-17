//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_VERIFY_ONLY=selected
// A function no other code names is an entry only inside `THRUST_VERIFY_ONLY`, and not when it is
// `#[thrust::ignored]`: neither `unselected` nor `opted_out` is checked.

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
