//@compile-flags: -Adead_code -C debug-assertions=off

// A lemma with a variant still cannot use itself at every value: the variant is checked at a
// call, not at a quantified use, so the use would prove the lemma from itself. Its companion
// `_thrust_lemma_rec_<name>`, which a recursive call is redirected to, is not a lemma to use.

#[thrust_macros::lemma]
#[thrust_macros::variant(n)]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(false)]
fn r(n: usize) {
    if n > 0 {
        r(n - 1);
    }
    thrust_macros::use_lemma!(forall(|m: usize| r(m))); //~ ERROR: a lemma cannot use itself in `use_lemma!(forall(..))`
}

#[thrust_macros::lemma]
#[thrust_macros::variant(n)]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(false)]
fn s(n: usize) {
    if n > 0 {
        s(n - 1);
    }
    thrust_macros::use_lemma!(forall(|m: usize| _thrust_lemma_rec_s(m))); //~ ERROR: `use_lemma!(forall(..))` uses a lemma, and `_thrust_lemma_rec_s` is not one
}

fn main() {}
