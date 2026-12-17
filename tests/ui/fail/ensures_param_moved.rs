//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// In an `ensures`, a parameter denotes its value at the call, also after the body moves it.

use thrust_macros::{ensures, requires};
#[requires(b <= v.len())]
#[ensures(result.len() >= v.len() - b + 1)]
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
