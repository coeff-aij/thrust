//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -Aunused_variables -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `pass/ghost_array_passed_on.rs`: a slice says nothing of its length.

use thrust_macros::{ensures, ghost, requires};
use thrust_models::Ghost;

type Rows = [[i64; 2]; 1];

#[requires(true)]
#[ensures(true)]
fn pass_on(s: &[[i64; 2]]) {
    let of_slice: Ghost<Rows> = ghost!(|s: &[[i64; 2]]| -> Rows { *s });
}

fn main() {}
