//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The loop changes `k` only through `r`, borrowed before it, so no place of `k` is written in
// the loop. What `k` is on entry, `n + 7`, is not kept: `k` is the value `r` leaves, and
// the invariant states it (`!r == k`) and what `*r` holds.
use thrust_macros::{ensures, invariant, requires};

#[requires(0 <= n && n < 1000)]
#[ensures(result == 2 * n + 7)]
fn offset(n: i64) -> i64 {
    let mut k = n + 7;
    let r = &mut k;
    let mut i = 0_i64;
    while i < n {
        invariant!(|i: i64, n: i64, r: &mut i64, k: i64|
            0 <= i && i <= n && *r == n + 7 + i && !r == k);
        *r += 1;
        i += 1;
    }
    k
}

fn main() {}
