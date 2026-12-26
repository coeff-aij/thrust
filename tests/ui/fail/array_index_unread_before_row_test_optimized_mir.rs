//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off -C opt-level=2
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
//@rustc-env: THRUST_OPTIMIZED_MIR=1

// Optimized MIR gives the check of `s[j][i]` the condition of the check of `b[i]`, where `j` may be
// no index of `s`.

#[thrust_macros::requires(i < 2 || j >= (*s).len())]
#[thrust_macros::ensures(true)]
fn f(b: &[i64; 2], s: &[[i64; 2]], i: usize, j: usize) -> i64 {
    let _ = b[i];
    if j >= s.len() {
        return 0;
    }
    s[j][i]
}

fn main() {}
