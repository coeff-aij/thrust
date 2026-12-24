//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_CHECK_UNCALLED_FNS=1
// `guarded`, which no other code of the crate names, is checked for every argument, so the
// precondition `below_ten` relies on is not established at `x` from 10 to 14.

fn below_ten(x: i64) -> i64 {
    assert!(x < 10);
    x + 1
}

pub fn guarded(x: i64) -> i64 {
    if x < 15 { below_ten(x) } else { 0 }
}

fn main() {}
