//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A direct use of a lemma over an enum that recurs in its own payload: the proof reads the second
// element, whose `>= 0` the list of a run has.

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
    List::Cons(_, t) => match *t { List::Cons(n, _) => n >= 0, List::Nil => true },
    List::Nil => true,
})]
fn second_nonneg<'a>(l: List<'a>) {
    match l {
        List::Cons(_, t) => match *t {
            List::Cons(n, _) => {
                let _read = n;
            }
            List::Nil => {}
        },
        List::Nil => {}
    }
}

#[requires(true)]
#[ensures(match l {
    List::Cons(_, t) => match *t { List::Cons(n, _) => n >= 0, List::Nil => true },
    List::Nil => true,
})]
fn at_value<'a>(l: List<'a>) {
    use_lemma!(second_nonneg(l));
}

fn main() {}
