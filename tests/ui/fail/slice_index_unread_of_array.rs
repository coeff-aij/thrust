//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The check of an array compares with a constant and does not name the array: the guard checks
// `i` against the length of `b`, and the arm reads `a[i]` of a slice after that check.

#[thrust_macros::requires(i < (*a).len())]
#[thrust_macros::ensures(result == (*a)[i])]
fn f(a: &[i64], b: &[i64; 2], i: usize) -> i64 {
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
