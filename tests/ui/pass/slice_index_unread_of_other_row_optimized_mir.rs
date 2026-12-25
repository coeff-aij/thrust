//@check-pass
//@compile-flags: -C debug-assertions=off -C opt-level=2
//@rustc-env: THRUST_OPTIMIZED_MIR=1
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The guard checks `k` against the row `s[j]` and reads no element, and the arm reads `s[i][k]`
// after that check: the two rows are told apart.

#[thrust_macros::requires(
    i < (*s).len() && j < (*s).len() && k < (*(*s)[i]).len() && k < (*(*s)[j]).len()
)]
#[thrust_macros::ensures(result == (*(*s)[i])[k])]
fn f(s: &[&[i64]], i: usize, j: usize, k: usize) -> i64 {
    match s[i][k] {
        x if {
            let _ = s[j][k];
            true
        } =>
        {
            x
        }
        _ => 0,
    }
}

fn main() {}
