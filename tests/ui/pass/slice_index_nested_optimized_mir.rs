//@check-pass
//@compile-flags: -C debug-assertions=off -C opt-level=2
//@rustc-env: THRUST_OPTIMIZED_MIR=1
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// Optimized MIR loads the row `s[i]` once for the bounds check and again, after the check, for the
// element: the check and the element are of the same row.

#[thrust_macros::requires(i < (*s).len() && k < (*(*s)[i]).len())]
#[thrust_macros::ensures(result == (*(*s)[i])[k])]
fn element(s: &[&[i64]], i: usize, k: usize) -> i64 {
    s[i][k]
}

fn main() {}
