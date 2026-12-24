//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_CHECK_OVERFLOW=conversions THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The length of a slice is read in a proof where the `requires` bounds it, and an element is read with
// no bound of the length: only the index has to be in bounds.

use thrust_macros::{ensures, lemma, requires};

#[lemma]
#[requires(s.len() <= usize::MAX)]
#[ensures(s.len() <= usize::MAX)]
fn len_fits(s: &[i64]) {
    let _len = s.len();
}

#[lemma]
#[requires(i < s.len())]
#[ensures(s[i] == s[i])]
fn element(s: &[i64], i: usize) {
    let _read = s[i];
}

fn main() {}
