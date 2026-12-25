//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -C opt-level=2
//@rustc-env: THRUST_OPTIMIZED_MIR=1
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `s[i][i]` in optimized MIR, where only the outer `[i]` is known to be in bounds: the inner bounds
// check, against the length of a copy of `s[i]`, can fail.

#[thrust_macros::requires(i < (*s).len())]
#[thrust_macros::ensures(result == (*(*s)[i])[i])]
fn diagonal(s: &[&[i64]], i: usize) -> i64 {
    s[i][i]
}

fn main() {}
