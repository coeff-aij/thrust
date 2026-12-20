//@check-pass
//@compile-flags: -C debug-assertions=off
// Without `THRUST_CHECK_UNCALLED_FNS`, a function without a contract that no other code names is
// checked only under its callers' preconditions, so `uncalled` is not checked; marked
// `#[thrust::callable]`, it is.

pub fn uncalled(x: i64) -> i64 {
    assert!(x < 10);
    x
}

fn main() {}
