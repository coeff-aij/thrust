//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables -A unreachable-code

// rustc gives a call no return block where its result type has no values. The sort of such a type
// has one, `()` for `Infallible`, so the call in a lemma does not make what follows unreachable.
use std::convert::Infallible;
use thrust_macros::{ensures, lemma, requires, use_lemma};

#[lemma]
#[requires(true)]
#[ensures(true)]
fn same(x: Infallible) -> Infallible {
    x
}

#[lemma]
#[requires(true)]
#[ensures(false)]
fn wrong(x: Infallible) {
    same(x);
}

fn main() {
    use_lemma!(forall(|x: Infallible| wrong(x)));
    let x = 0i64;
    assert!(x == 1);
}
