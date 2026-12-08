//@compile-flags: -Adead_code -C debug-assertions=off

// A quantified value is passed only at its own type: an argument that rustc coerces (here an
// array reference to a slice reference) is rejected.

#[thrust_macros::lemma]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(true)]
fn takes_slice(_s: &[i64]) {}

fn uses() {
    thrust_macros::proof!(forall(|a: &[i64; 2]| takes_slice(a))); //~ ERROR: `proof!(forall(..))` passes this argument at
}

fn main() {}
