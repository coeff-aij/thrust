//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

use thrust_macros::{ensures, logic, requires};
#[logic]
#[thrust_macros::variant(k)]
fn sum(s: &[i64], k: usize) -> i64 {
    if k <= 0 { 0 } else { sum(s, k - 1) + s[k - 1] }
}

#[requires(k <= s.len())]
#[ensures(result == sum(s, k - 1))]
fn sum_prefix(s: &[i64], k: usize) -> i64 {
    if k == 0 {
        0
    } else {
        sum_prefix(s, k - 1) + s[k - 1]
    }
}

fn main() {}
