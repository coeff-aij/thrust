//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The guard checks `i` against `b` and reads no element, and the arm reads `a[i]` after that
// check: the check of `b` is not taken for the check of that read.

#[thrust_macros::requires(i < (*a).len() && i < (*b).len())]
#[thrust_macros::ensures(result == (*a)[i])]
fn f(a: &[i64], b: &[i64], i: usize) -> i64 {
    match a[i] {
        x if {
            let _ = b[i];
            true
        } =>
        {
            x
        }
        _ => 0,
    }
}

fn main() {}
