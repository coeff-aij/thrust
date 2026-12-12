//@compile-flags: -Adead_code -C debug-assertions=off

// A lemma without a contract has it inferred: unknowns that a quantified use would assume under a
// quantifier, where a clause cannot have them.

#[thrust_macros::lemma]
fn nonneg(_n: usize) {}

#[thrust_macros::requires(true)]
#[thrust_macros::ensures(true)]
fn uses() {
    thrust_macros::use_lemma!(forall(|m: usize| nonneg(m))); //~ ERROR: `use_lemma!(forall(..))` needs the contract of `nonneg` written
}

fn main() {}
