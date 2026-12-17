//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The loop changes `s.0` only through `r`, borrowed before it, so no place of `s` is written in
// the loop; `s.0 == n + 7` is not kept, and `s.1 == n + 3` is.

use thrust_macros::{ensures, invariant, requires};
#[requires(0 <= n && n < 1000)]
#[ensures(result == n + 7)]
fn offset(n: i64) -> i64 {
    let mut s = (n + 7, n + 3);
    {
        let r = &mut s.0;
        let mut i = 0_i64;
        while i < n {
            invariant!(|i: i64, n: i64| 0 <= i && i <= n);
            *r += 1;
            i += 1;
        }
    }
    s.0
}
fn main() {}
