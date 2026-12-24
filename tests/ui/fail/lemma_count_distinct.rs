//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

use thrust_macros::{ensures, lemma, logic, predicate, requires};
use thrust_models::implies;
use thrust_models::forall;
use thrust_models::model::Int;

// Among pairwise distinct entries a value occurs at most once.

#[logic]
#[thrust_macros::variant(k)]
fn occ(x: usize, s: &[usize], k: usize) -> usize {
    if k <= 0 { 0 } else { occ(x, s, k - 1) + if s[k - 1] == x { 1 } else { 0 } }
}

#[predicate]
fn distinct(s: &[usize], k: usize) -> bool {
    forall(|i: Int, j: Int| implies(0 <= i && i < j && j < k, s[i] != s[j]))
}

#[lemma]
#[thrust_macros::variant(k)]
#[requires(forall(|i: Int| 0 <= i && i < k ==> s[i] != x))]
#[ensures(occ(x, s, k) == 0)]
fn absent(x: usize, s: &[usize], k: usize) {
    if k > 0 {
        absent(x, s, k - 1);
    }
}

#[lemma]
#[thrust_macros::variant(k)]
#[requires(k <= s.len() && distinct(s, k))]
#[ensures(occ(x, s, k) <= 0)]
fn distinct_at_most_once(x: usize, s: &[usize], k: usize) {
    if k > 0 {
        if s[k - 1] == x {
            absent(x, s, k - 1);
        } else {
            distinct_at_most_once(x, s, k - 1);
        }
    }
}

fn main() {}
