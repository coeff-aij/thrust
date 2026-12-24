//@compile-flags: -Adead_code -C debug-assertions=off

// A quantified use of a lemma holds of the values that have the facts of the binder's type. Those of an
// unsigned field inside an enum that recurs in its own payload no finite formula states, so the
// use is refused; a direct use is not (`tests/ui/pass/lemma_recursive_enum.rs`).

use thrust_macros::{ensures, lemma, requires, use_lemma};
use thrust_models::Model;

enum List {
    Nil,
    Cons(u64, Box<List>),
}

impl Model for List {
    type Ty = Self;
}

#[lemma]
#[requires(true)]
#[ensures(true)]
fn trivial(l: List) {}

fn main() {
    use_lemma!(forall(|l: List| trivial(l)));
    //~^ ERROR: cannot all be stated
}
