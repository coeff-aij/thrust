//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The loop runs one step too far, so the bounds check of its last iteration fails.

#[thrust_macros::requires(i < (*s).len())]
fn last(s: &[&[i64]], i: usize) -> i64 {
    let mut last = 0;
    let mut k = 0;
    while k <= s[i].len() {
        last = s[i][k];
        k += 1;
    }
    last
}

fn main() {}
