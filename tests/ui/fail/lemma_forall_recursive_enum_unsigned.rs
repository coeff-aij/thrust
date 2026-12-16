//@compile-flags: -Adead_code -C debug-assertions=off

// `use_lemma!(forall(..))` assumes a lemma's contract at every value of its binders, which range
// over the facts of their types. Inside an enum that recurs in its own payload the facts of an
// unsigned field cannot be stated, so such a binder is rejected, as an annotation's is.
use thrust_models::Model;

pub enum List {
    Nil,
    Cons(u64, Box<List>),
}

impl Model for List {
    type Ty = Self;
}

#[thrust_macros::lemma]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(true)]
pub fn trivial(l: List) {}

fn main() {
    thrust_macros::use_lemma!(forall(|l: List| trivial(l)));
    //~^ ERROR: cannot all be stated
}
