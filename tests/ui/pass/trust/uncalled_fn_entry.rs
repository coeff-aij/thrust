//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_CHECK_UNCALLED_FNS=1
// A function without a contract that no other code of the crate names is checked for every
// argument, as one marked `#[thrust::callable]` is: `guarded` and `count_down`, which calls only
// itself. A function that code names keeps the precondition its callers establish: `below_ten`,
// called by `guarded`.

fn below_ten(x: i64) -> i64 {
    assert!(x < 10);
    x + 1
}

pub fn guarded(x: i64) -> i64 {
    if x < 5 { below_ten(x) } else { 0 }
}

fn count_down(n: u32) -> u32 {
    if n == 0 { 0 } else { count_down(n - 1) }
}

fn main() {}
