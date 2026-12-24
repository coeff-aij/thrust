//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The variant must be non-negative where the lemma calls itself, not only decrease.
use thrust_macros::{ensures, lemma, requires};
#[lemma]
#[thrust_macros::variant(k + 8)]
#[requires(k >= -10)]
#[ensures(k >= -10)]
fn down(k: i64) {
    if k > -10 {
        down(k - 1);
    }
}

fn main() {}
