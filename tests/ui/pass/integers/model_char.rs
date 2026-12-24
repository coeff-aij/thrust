//@check-pass
//@compile-flags: -Adead_code -A unused-variables -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The model of a `char` is itself: a contract can state the `char`s of a `Vec<char>`, and
// `ghost!` and `choose!` can make a `char`.
use thrust_macros::{choose, ensures, ghost, predicate, proof_assert, requires};
use thrust_models::model::Int;
use thrust_models::{exists, forall, Ghost};

#[ensures(forall(|i: Int| (0 <= i && i < (*v).len()) ==> (*v)[i] <= char::MAX))]
fn chars_in_range(v: &Vec<char>) {}

#[predicate]
fn max_exists(n: i64) -> bool {
    exists(|c: char| n == 0 && c == char::MAX)
}

#[requires(max_exists(n))]
#[ensures(true)]
fn by_choose(n: i64) {
    let c = choose!(|n: i64| -> char { max_exists(n) });
    proof_assert!(|c: Ghost<char>| c == char::MAX);
}

fn by_ghost(c: char) {
    let g = ghost!(|c: char| -> char { c });
    proof_assert!(|g: Ghost<char>, c: char| g == c);
}

fn main() {
    by_choose(0);
    by_ghost('a');
}
