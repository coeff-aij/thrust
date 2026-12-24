//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The length of an array inside an array is a fact of its type, which the quantified use asks for:
// `s` has it once its elements are read.

use thrust_macros::{ensures, lemma, requires, use_lemma};

#[lemma]
#[requires(true)]
#[ensures(s[0].len() == 3)]
fn inner_len(s: [[i64; 3]; 2]) {
    let _read = s[0];
}

#[requires(true)]
#[ensures(s[0].len() == 3)]
fn at_value(s: [[i64; 3]; 2]) {
    let _elems = (s[0], s[1]);
    use_lemma!(forall(|t: [[i64; 3]; 2]| inner_len(t)));
}

fn main() {
    at_value([[1, 2, 3], [4, 5, 6]]);
}
