//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// Nothing bounds `k` in the row `s[i]`.

#[thrust_macros::requires(i < (*s).len())]
#[thrust_macros::ensures(result == (*(*s)[i])[k])]
fn element(s: &[&[i64]], i: usize, k: usize) -> i64 {
    s[i][k]
}

fn main() {}
