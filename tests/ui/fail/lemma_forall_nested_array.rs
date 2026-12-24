//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The proof of `inner_len` reads an array of length 3 out of an array, so the quantified use says it of
// the sequences whose elements have that length only: of every sequence it would be false.

use thrust_macros::{ensures, lemma, requires, use_lemma};

#[lemma]
#[requires(true)]
#[ensures(s[0].len() == 3)]
fn inner_len(s: [[i64; 3]; 2]) {
    let _read = s[0];
}

fn main() {
    use_lemma!(forall(|s: [[i64; 3]; 2]| inner_len(s)));
    let zero = 0i64;
    assert!(zero == 1);
}
