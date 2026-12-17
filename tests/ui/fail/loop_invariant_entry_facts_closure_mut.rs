//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The loop changes `k` only through `bump`, a closure that captures it by `&mut` before the
// loop, so no place of `k` is written in the loop; `k == n + 7` is not kept, and `m` is.

use thrust_macros::{ensures, invariant, requires};
#[requires(0 <= n && n < 1000)]
#[ensures(result == n + 7)]
fn offset(n: i64) -> i64 {
    let mut k = n + 7;
    let m = n + 3;
    {
        let mut bump = || k += 1;
        let mut i = 0_i64;
        while i < n {
            invariant!(|i: i64, n: i64| 0 <= i && i <= n);
            bump();
            i += 1;
        }
    }
    k
}
fn main() {}
