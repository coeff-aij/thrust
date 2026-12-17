//@compile-flags: -Adead_code -C debug-assertions=off

// A cycle that mixes a quantified use and a plain call is a cycle: `ping` uses `pong` at every
// value, and `pong` calls `ping`.

use thrust_macros::{ensures, lemma, requires};
#[lemma]
#[requires(true)]
#[ensures(false)]
fn ping(_n: usize) {
    thrust_macros::use_lemma!(forall(|m: usize| pong(m)));
}

#[lemma]
#[requires(true)]
#[ensures(false)]
fn pong(n: usize) {
    ping(n); //~ ERROR: mutual recursion between lemmas is not supported
}

fn main() {}
