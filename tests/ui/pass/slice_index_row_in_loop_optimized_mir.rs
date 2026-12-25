//@check-pass
//@compile-flags: -C debug-assertions=off -C opt-level=2
//@rustc-env: THRUST_OPTIMIZED_MIR=1
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// Optimized MIR loads the row `s[i]` after the bounds check of `k` in each iteration: the call that
// replaces the check reads this iteration's row, not the one loaded by the iteration before.

#[thrust_macros::requires(i < (*s).len())]
fn last(s: &[&[i64]], i: usize) -> i64 {
    let mut last = 0;
    let mut k = 0;
    while k < s[i].len() {
        last = s[i][k];
        k += 1;
    }
    last
}

fn main() {}
