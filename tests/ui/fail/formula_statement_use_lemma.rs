//@compile-flags: -C debug-assertions=off -A unused-variables
//@no-rustfix
// A lemma use is a step of the program, not a part of a formula.
use thrust_macros::{ensures, lemma, proof_assert, requires, use_lemma};

#[lemma]
#[requires(x > 0)]
#[ensures(x + x > x)]
fn doubled_is_greater(x: i64) {}

fn f(x: i64) {
    proof_assert!({
        use_lemma!(doubled_is_greater(1)); //~ ERROR: a formula has no statements
        x == x
    });
}

fn main() {
    f(1);
}
