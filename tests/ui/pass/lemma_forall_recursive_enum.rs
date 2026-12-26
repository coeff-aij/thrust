//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `fail/lemma_forall_recursive_enum.rs`: a list that a run computed is one the quantified use
// holds of.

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

#[requires(true)]
#[ensures(match l {
    List::Cons(n, _) => n >= 0,
    List::Nil => true,
})]
fn of_local<'a>(l: List<'a>) {
    use_lemma!(forall(|l: List| nonneg(l)));
}

fn main() {}
