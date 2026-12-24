//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

use thrust_macros::{ensures, lemma, logic, predicate, requires};
use thrust_models::implies;
use thrust_models::forall;
use thrust_models::model::{Int, UInt};

// Pigeonhole: when every value below `b` occurs at most once, at most `b` entries are below
// `b`. By induction on `b`, using `count_below_succ` at each step.

#[logic]
#[thrust_macros::variant(k)]
fn occ(x: usize, s: &[usize], k: usize) -> usize {
    if k <= 0 { 0 } else { occ(x, s, k - 1) + if s[k - 1] == x { 1 } else { 0 } }
}

#[logic]
#[thrust_macros::variant(k)]
fn cnt_lt(s: &[usize], k: usize, b: usize) -> usize {
    if k <= 0 { 0 } else { cnt_lt(s, k - 1, b) + if s[k - 1] < b { 1 } else { 0 } }
}

#[predicate]
fn nonneg(s: &[usize], k: usize) -> bool {
    forall(|i: Int| implies(0 <= i && i < k, s[i] >= 0))
}

#[lemma]
#[thrust_macros::variant(k)]
#[ensures(cnt_lt(s, k, b + 1) == cnt_lt(s, k, b) + occ(b, s, k))]
fn count_below_succ(s: &[usize], k: usize, b: usize) {
    if k > 0 {
        count_below_succ(s, k - 1, b);
    }
}

#[lemma]
#[thrust_macros::variant(k)]
#[requires(b == 0 && nonneg(s, k))]
#[ensures(cnt_lt(s, k, b) == 0)]
fn count_below_zero(s: &[usize], k: usize, b: usize) {
    if k > 0 {
        count_below_zero(s, k - 1, b);
    }
}

#[lemma]
#[thrust_macros::variant(b)]
#[requires(nonneg(s, n) && forall(|x: UInt| x < b ==> occ(x, s, n) <= 1))]
#[ensures(cnt_lt(s, n, b) < b)]
fn pigeonhole_count_below(s: &[usize], n: usize, b: usize) {
    if b > 0 {
        pigeonhole_count_below(s, n, b - 1);
        count_below_succ(s, n, b - 1);
    } else {
        count_below_zero(s, n, b);
    }
}

fn main() {}
