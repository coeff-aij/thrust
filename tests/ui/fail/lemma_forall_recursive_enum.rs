//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A quantified use of a lemma holds of the values that have the facts of the binder's type. No finite
// formula states those of an enum that recurs in its own payload, so of which lists it holds is not
// known: of every one it would be false, and the wrong assertion would verify.

use thrust_macros::{ensures, lemma, requires, use_lemma};
use thrust_models::Model;

#[derive(Clone, Copy)]
enum List<'a> {
    Nil,
    Cons(u64, &'a List<'a>),
}

impl<'a> Model for List<'a> {
    type Ty = Self;
}

#[lemma]
#[requires(true)]
#[ensures(match l {
    List::Cons(n, _) => n >= 0,
    List::Nil => true,
})]
fn nonneg<'a>(l: List<'a>) {
    match l {
        List::Cons(n, _) => {
            let _read = n;
        }
        List::Nil => {}
    }
}

fn main() {
    let z = 0i64;
    use_lemma!(forall(|l: List| nonneg(l)));
    assert!(z == 1);
}
