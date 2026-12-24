//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=300
// The solver takes 109 s alone on one thread (measured 2026-11-10, coar:ce3cea65b); the timeout leaves margin.

// In an `ensures`, a parameter denotes its value at the call, also after the body moves it.

use thrust_macros::{ensures, requires};
#[requires(b <= v.len())]
#[ensures(result.len() >= v.len() - b)]
fn skip_some(v: Vec<u32>, b: usize) -> Vec<u32> {
    let mut out = Vec::new();
    let mut skipped = 0;
    for x in v {
        if skipped < b {
            skipped += 1;
        } else {
            out.push(x);
        }
    }
    out
}

fn main() {}
