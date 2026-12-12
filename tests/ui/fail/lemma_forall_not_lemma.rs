//@compile-flags: -Adead_code -C debug-assertions=off

// A quantified use takes a lemma's contract, which only a lemma's verified body establishes.

#[thrust_macros::requires(true)]
#[thrust_macros::ensures(false)]
fn helper(_n: usize) {
    loop {}
}

fn uses_helper() {
    thrust_macros::use_lemma!(forall(|m: usize| helper(m))); //~ ERROR: `use_lemma!(forall(..))` uses a lemma, and `helper` is not one
}

// Used at every value of its parameter in its own body, a lemma would prove itself.
#[thrust_macros::lemma]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(false)]
fn circular(_n: usize) {
    thrust_macros::use_lemma!(forall(|m: usize| circular(m))); //~ ERROR: a lemma cannot use itself in `use_lemma!(forall(..))`
}

// Nor through another lemma: a quantified use is a call for the check of cycles.
#[thrust_macros::lemma]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(false)]
fn ping(_n: usize) {
    thrust_macros::use_lemma!(forall(|m: usize| pong(m)));
}

#[thrust_macros::lemma]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(false)]
fn pong(_n: usize) {
    thrust_macros::use_lemma!(forall(|m: usize| ping(m))); //~ ERROR: mutual recursion between lemmas is not supported
}

fn main() {}
