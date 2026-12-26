//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `let _ = a[i];` checks `a[i]` but never uses the element, and `b[i]` follows
// with the same index: each slice keeps its own check.

#[thrust_macros::requires(i < (*a).len() && i < (*b).len())]
fn f(a: &[i64], b: &[i64], i: usize) -> i64 {
    let _ = a[i];
    b[i]
}

fn main() {}
