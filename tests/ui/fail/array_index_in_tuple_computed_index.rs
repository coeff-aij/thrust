//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
//@rustc-env: THRUST_SOLVER_TIMEOUT_SECS=60

// A branch and a call lie between the check of `i` and the use.

#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result == n)]
fn id(n: usize) -> usize {
    n
}

#[thrust_macros::requires(i <= (*t).0.len() && k < 3)]
#[thrust_macros::ensures(true)]
fn f(t: &([[i64; 3]; 2], i64), i: usize, k: usize, c: bool) -> i64 {
    t.0[i][if c { id(k) } else { 0 }]
}

fn main() {}
