//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A lemma's contract is assumed of every value, and its body never runs, so the drop of a
// parameter says nothing of the final value of a `&mut` in it: the lemma has to be given it.
use thrust_models::model::{Int, Mut};

#[thrust_macros::lemma]
#[thrust_macros::requires(*x == !x)]
#[thrust_macros::ensures(*x == !x)]
fn resolved(x: Mut<Int>) {}

fn main() {
    let mut n: i64 = 0;
    let p = &mut n;
    thrust_macros::use_lemma!(forall(|x: Mut<Int>| resolved(x)));
    *p = 5;
    assert!(n == 5);
}
