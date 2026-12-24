//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The tighter, real bound (64) does not follow from the two specifications.

use thrust_macros::{context, ensures};
#[context]
#[ensures(result <= 64)]
fn bit_counts(x: u64) -> u32 {
    x.trailing_zeros() + x.count_ones()
}

fn main() {}
