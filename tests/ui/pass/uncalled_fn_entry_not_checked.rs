//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_VERIFY_ONLY=selected THRUST_CHECK_UNCALLED_FNS=1
// A function no other code names is an entry only inside `THRUST_VERIFY_ONLY`: `unselected` is
// not checked.

pub fn selected(x: i64) -> i64 {
    x
}

pub fn unselected(x: i64) -> i64 {
    assert!(x < 10);
    x
}

fn main() {}
