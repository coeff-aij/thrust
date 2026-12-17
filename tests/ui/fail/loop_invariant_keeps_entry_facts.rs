//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The inner loop changes `k`, so neither loop keeps `k == n + 7` from its entry, and the
// `ensures` is false whenever the loops run.
use thrust_macros::{ensures, invariant, requires};

#[requires(0 <= n && n < 1000)]
#[ensures(result == n + 7)]
fn offset(n: i64) -> i64 {
    let mut k = n + 7;
    let mut i = 0_i64;
    while i < n {
        invariant!(|i: i64, n: i64| 0 <= i && i <= n);
        let mut j = 0_i64;
        while j < 2 {
            invariant!(|j: i64| 0 <= j && j <= 2);
            k += 1;
            j += 1;
        }
        i += 1;
    }
    k
}

fn main() {}
