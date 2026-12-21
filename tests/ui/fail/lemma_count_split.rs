//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

use thrust_macros::{ensures, invariant, lemma, logic, predicate, requires};
use thrust_models::implies;
use thrust_models::forall;
use thrust_models::model::{Int, UInt};

// After the loop, `use_lemma!` applies `below_count`, built from the counting lemmas: at least
// `n - b` of `n` distinct values below `n` are at least `b`, so `high` can be indexed at
// `n - b - 1`.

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

#[logic]
#[thrust_macros::variant(k)]
fn cnt_ge(s: &[usize], k: usize, b: usize) -> usize {
    if k <= 0 { 0 } else { cnt_ge(s, k - 1, b) + if s[k - 1] >= b { 1 } else { 0 } }
}

#[predicate]
fn distinct(s: &[usize], k: usize) -> bool {
    forall(|i: Int, j: Int| implies(0 <= i && i < j && j < k, s[i] != s[j]))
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
#[ensures(occ(x, s, k) <= 1)]
fn distinct_at_most_once(x: usize, s: &[usize], k: usize) {
    if k > 0 {
        if s[k - 1] == x {
            absent(x, s, k - 1);
        } else {
            distinct_at_most_once(x, s, k - 1);
        }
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
#[ensures(cnt_lt(s, n, b) <= b)]
fn pigeonhole_count_below(s: &[usize], n: usize, b: usize) {
    if b > 0 {
        pigeonhole_count_below(s, n, b - 1);
        count_below_succ(s, n, b - 1);
    } else {
        count_below_zero(s, n, b);
    }
}

#[lemma]
#[thrust_macros::variant(k)]
#[ensures(cnt_lt(s, k, b) + cnt_ge(s, k, b) == k)]
fn count_below_ge_total(s: &[usize], k: usize, b: usize) {
    if k > 0 {
        count_below_ge_total(s, k - 1, b);
    }
}

#[lemma]
#[thrust_macros::variant(k)]
#[requires(k <= s.len() && distinct(s, k))]
#[ensures(forall(|x: UInt| occ(x, s, k) <= 1))]
fn distinct_all_at_most_once(s: &[usize], k: usize) {
    if k > 0 {
        distinct_all_at_most_once(s, k - 1);
        absent(s[k - 1], s, k - 1);
    }
}

#[predicate]
fn distinct_below(s: &[usize], n: usize) -> bool {
    n == s.len()
    && distinct(s, n)
    && forall(|i: Int| implies(0 <= i && i < n, 0 <= s[i] && s[i] < n))
}

#[lemma]
#[requires(b <= n && distinct_below(s, n))]
#[ensures(cnt_ge(s, n, b) >= n - b)]
fn below_count(s: &[usize], n: usize, b: usize) {
    distinct_all_at_most_once(s, n);
    pigeonhole_count_below(s, n, b);
    count_below_ge_total(s, n, b);
}

#[requires(b < n && distinct_below(s, n))]
fn last_high(s: &[usize], n: usize, b: usize) -> usize {
    let mut low: Vec<usize> = Vec::new();
    let mut high: Vec<usize> = Vec::new();
    let mut t = 0;
    while t < n {
        invariant!(|s: &[usize], n: usize, b: usize, t: usize, high: Vec<usize>| {
            t <= n && b < n && distinct_below(s, n) && high.len() == cnt_ge(s, t, b)
        });
        if s[t] < b {
            low.push(s[t]);
        } else {
            high.push(s[t] - b);
        }
        t += 1;
    }
    thrust_macros::use_lemma!(below_count(s, n, b));
    high[n - b]
}

fn main() {}
