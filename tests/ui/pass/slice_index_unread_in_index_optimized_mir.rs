//@check-pass
//@compile-flags: -C debug-assertions=off -C opt-level=2
//@rustc-env: THRUST_OPTIMIZED_MIR=1
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The index of the row checks `i` against `b` and reads no element, and `s[i]` is read after that
// check: the check of `b` is not taken for the check of that read.

#[thrust_macros::requires(i < (*s).len() && 0 < (*(*s)[i]).len() && i < (*b).len())]
#[thrust_macros::ensures(result == (*(*s)[i])[0])]
fn f(s: &[&[i64]], b: &[i64], i: usize) -> i64 {
    s[i][{
        b[i];
        0
    }]
}

fn main() {}
