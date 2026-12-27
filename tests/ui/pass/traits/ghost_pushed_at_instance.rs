//@check-pass
//@compile-flags: -Adead_code -Aunused_variables -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A ghost of an array is pushed to a vector: the vector that the call leaves is described by the contract,
// so only the one passed is asked to hold values of the type.

use thrust_macros::{ensures, ghost, requires};
use thrust_models::Ghost;

#[requires(true)]
#[ensures(result == 1)]
fn pushed(a: [i64; 2]) -> usize {
    let g: Ghost<[i64; 2]> = ghost!(|a: [i64; 2]| -> [i64; 2] { a });
    let mut v = Vec::new();
    v.push(g);
    v.len()
}

fn main() {}
