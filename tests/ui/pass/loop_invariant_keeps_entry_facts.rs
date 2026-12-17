//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// A loop with a written invariant keeps what held on its entry of the variables it does not
// change: neither invariant restates `k == n + 7`, set before the outer loop, nor `n < 1000` of
// the `requires`, nor, in the inner loop, the bounds of `i`.
use thrust_macros::{ensures, invariant, requires};

#[requires(0 <= n && n < 1000)]
#[ensures(result == n + 7)]
fn offset(n: i64) -> i64 {
    let k = n + 7;
    let mut i = 0_i64;
    while i < n {
        invariant!(|i: i64, n: i64| 0 <= i && i <= n);
        let mut j = 0_i64;
        while j < 2 {
            invariant!(|j: i64| 0 <= j && j <= 2);
            j += 1;
        }
        i += 1;
    }
    k
}

fn main() {}
