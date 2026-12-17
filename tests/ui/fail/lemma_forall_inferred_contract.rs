//@compile-flags: -Adead_code -C debug-assertions=off

// A lemma without a contract has it inferred: unknowns that a quantified use would assume under a
// quantifier, where a clause cannot have them.

use thrust_macros::{ensures, requires};
#[thrust_macros::lemma]
fn nonneg(_n: usize) {}

#[requires(true)]
#[ensures(true)]
fn uses() {
    thrust_macros::use_lemma!(forall(|m: usize| nonneg(m))); //~ ERROR: `use_lemma!(forall(..))` needs the contract of `nonneg` written
}

fn main() {}
