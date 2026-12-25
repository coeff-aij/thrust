//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -Aunused_variables -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The length of the array is the caller's: at `N = 2` the empty sequence is no value of its type.

use thrust_macros::{ensures, requires};
use thrust_models::{model::Seq, Ghost};

#[requires(true)]
#[ensures(true)]
fn empty<const N: usize>() -> Ghost<[i64; N]> {
    thrust_macros::ghost!(|| -> [i64; N] { Seq::empty() })
}

fn main() {
    empty::<2>();
}
