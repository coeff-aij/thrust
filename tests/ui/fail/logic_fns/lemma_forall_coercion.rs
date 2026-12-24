//@compile-flags: -Adead_code -C debug-assertions=off

// A quantified value is passed only at its own type: an argument that rustc coerces (here an
// array reference to a slice reference) is rejected.

use thrust_macros::{ensures, lemma, requires};
#[lemma]
#[requires(true)]
#[ensures(true)]
fn takes_slice(_s: &[i64]) {}

fn uses() {
    thrust_macros::use_lemma!(forall(|a: &[i64; 2]| takes_slice(a))); //~ ERROR: `use_lemma!(forall(..))` passes this argument at
}

fn main() {}
