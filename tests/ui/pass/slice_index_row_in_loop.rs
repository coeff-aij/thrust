//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The row `s[i]` is read twice in each iteration, for its length and for the element.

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
