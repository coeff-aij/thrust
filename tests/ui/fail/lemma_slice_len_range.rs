//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_CHECK_OVERFLOW=conversions THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The length of a slice fits `usize` in a run. A lemma is assumed of every sequence, so its proof does
// not have that of `s`.

use thrust_macros::{ensures, lemma, requires};

#[lemma]
#[requires(true)]
#[ensures(s.len() <= usize::MAX)]
fn len_fits(s: &[i64]) {
    let _len = s.len();
}

fn main() {}
