//! Counting over a sequence of indices (`IndexSeq`): how many entries of the first `k` hold the
//! index `x`, an index below `b` or at least `b`, the lemmas that relate these counts by
//! induction, `permutation_split` (of `n` distinct indices at least `n - b` are at least `b`),
//! the pigeonhole principle `every_index_occurs` (`n` distinct indices below `n` hold every
//! index below `n`, each once by `occurs_once`) and `inverse_permutation` (the inverse of such a
//! permutation is one).
#![allow(thrust::repeated_formula, reason = "the repeated formulas are not named by predicates yet: a predicate changes the emitted clauses, so naming them is left to a change checked with the solver")]

use thrust_macros::{ensures, lemma, logic, predicate, requires};
use thrust_models::implies;
use crate::thrust_models;
use thrust_models::model::Int;
use thrust_models::{exists, forall, Ghost};

use super::{IndexSeq, USize};

/// The entries among the first `k` of `s` whose index is `x`.
#[logic]
#[thrust_macros::variant(k)]
pub fn occ<S: IndexSeq>(x: USize, s: S, k: USize) -> USize {
    if k <= 0 {
        0
    } else {
        occ::<S>(x, s, k - 1) + if S::at(s, k - 1) == x { 1 } else { 0 }
    }
}

/// The entries among the first `k` of `s` whose index is below `b`.
#[logic]
#[thrust_macros::variant(k)]
pub fn cnt_lt<S: IndexSeq>(s: S, k: USize, b: USize) -> USize {
    if k <= 0 {
        0
    } else {
        cnt_lt::<S>(s, k - 1, b) + if S::at(s, k - 1) < b { 1 } else { 0 }
    }
}

/// The entries among the first `k` of `s` whose index is at least `b`.
#[logic]
#[thrust_macros::variant(k)]
pub fn cnt_ge<S: IndexSeq>(s: S, k: USize, b: USize) -> USize {
    if k <= 0 {
        0
    } else {
        cnt_ge::<S>(s, k - 1, b) + if S::at(s, k - 1) >= b { 1 } else { 0 }
    }
}

/// The first `k` entries of `s` have distinct indices.
#[predicate]
pub fn distinct<S: IndexSeq>(s: S, k: USize) -> bool {
    forall(|i: USize, j: USize| {
        implies(0 <= i && i < j && j < k, S::at(s, i) != S::at(s, j))
    })
}

/// An index bound one higher counts the entries at the bound as well.
#[lemma]
#[thrust_macros::variant(k)]
#[ensures(cnt_lt::<S>(s, k, b + 1) == cnt_lt::<S>(s, k, b) + occ::<S>(b, s, k))]
pub fn count_below_succ<S: IndexSeq>(s: Ghost<S>, k: usize, b: usize) {
    if k > 0 {
        count_below_succ(s, k - 1, b);
    }
}

/// The index of entry `k` does not occur among the first `j <= k` when the first `k + 1` are
/// distinct.
#[lemma]
#[thrust_macros::variant(j)]
#[requires(j <= k && distinct::<S>(s, k + 1))]
#[ensures(occ::<S>(S::at(s, k), s, j) == 0)]
pub fn absent<S: IndexSeq>(s: Ghost<S>, k: usize, j: usize) {
    if j > 0 {
        absent(s, k, j - 1);
    }
}

/// Distinct entries hold each index at most once.
#[lemma]
#[thrust_macros::variant(k)]
#[requires(distinct::<S>(s, k))]
#[ensures(forall(|x: USize| occ::<S>(x, s, k) <= 1))]
pub fn distinct_all_at_most_once<S: IndexSeq>(s: Ghost<S>, k: usize) {
    if k > 0 {
        distinct_all_at_most_once(s, k - 1);
        absent(s, k - 1, k - 1);
    }
}

/// No index is below 0.
#[lemma]
#[thrust_macros::variant(k)]
#[requires(b == 0)]
#[ensures(cnt_lt::<S>(s, k, b) == 0)]
pub fn count_below_zero<S: IndexSeq>(s: Ghost<S>, k: usize, b: usize) {
    if k > 0 {
        count_below_zero(s, k - 1, b);
    }
}

/// The pigeonhole bound: when every index below `b` occurs at most once, at most `b`
/// entries are below `b`.
#[lemma]
#[thrust_macros::variant(b)]
#[requires(forall(|x: USize| x < b ==> occ::<S>(x, s, n) <= 1))]
#[ensures(cnt_lt::<S>(s, n, b) <= b)]
pub fn pigeonhole_count_below<S: IndexSeq>(s: Ghost<S>, n: usize, b: usize) {
    if b > 0 {
        pigeonhole_count_below(s, n, b - 1);
        count_below_succ(s, n, b - 1);
    } else {
        count_below_zero(s, n, b);
    }
}

/// Every entry is below `b` or at least `b`.
#[lemma]
#[thrust_macros::variant(k)]
#[ensures(cnt_lt::<S>(s, k, b) + cnt_ge::<S>(s, k, b) == k)]
pub fn count_below_ge_total<S: IndexSeq>(s: Ghost<S>, k: usize, b: usize) {
    if k > 0 {
        count_below_ge_total(s, k - 1, b);
    }
}

/// The permutation split: of `n` distinct indices, at least `n - b` are at least `b`.
#[lemma]
#[requires(b <= n && distinct::<S>(s, n))]
#[ensures(cnt_ge::<S>(s, n, b) >= n - b)]
pub fn permutation_split<S: IndexSeq>(s: Ghost<S>, n: usize, b: usize) {
    distinct_all_at_most_once(s, n);
    pigeonhole_count_below(s, n, b);
    count_below_ge_total(s, n, b);
}

/// Entries all below `b` are all counted below `b`.
#[lemma]
#[thrust_macros::variant(k)]
#[requires(forall(|j: USize| 0 <= j && j < k ==> S::at(s, j) < b))]
#[ensures(cnt_lt::<S>(s, k, b) == k)]
pub fn all_below<S: IndexSeq>(s: Ghost<S>, k: usize, b: usize) {
    if k > 0 {
        all_below(s, k - 1, b);
    }
}

/// Of `n` distinct indices below `n`, at least `b <= n` are below `b`: going down from `b = n`,
/// each index the bound drops holds at most one entry.
#[lemma]
#[thrust_macros::variant(n - b)]
#[requires(
    b <= n
        && distinct::<S>(s, n)
        && forall(|j: USize| 0 <= j && j < n ==> S::at(s, j) < n)
)]
#[ensures(cnt_lt::<S>(s, n, b) >= b)]
pub fn below_at_least<S: IndexSeq>(s: Ghost<S>, n: usize, b: usize) {
    if b < n {
        below_at_least(s, n, b + 1);
        count_below_succ(s, n, b);
        distinct_all_at_most_once(s, n);
    } else {
        all_below(s, n, b);
    }
}

/// An index that the first `k` entries count is the index of one of them.
#[lemma]
#[thrust_macros::variant(k)]
#[ensures(forall(|x: USize|
    occ::<S>(x, s, k) >= 1 ==> exists(|j: USize| 0 <= j && j < k && S::at(s, j) == x)
))]
pub fn occurs<S: IndexSeq>(s: Ghost<S>, k: usize) {
    if k > 0 {
        occurs(s, k - 1);
    }
}

/// `n` distinct indices below `n` hold `i < n` once, as at least `i + 1` of them are below `i + 1`
/// and at most `i` below `i`.
#[lemma]
#[requires(
    i < n
        && distinct::<S>(s, n)
        && forall(|j: USize| 0 <= j && j < n ==> S::at(s, j) < n)
)]
#[ensures(occ::<S>(i, s, n) == 1)]
pub fn occurs_once<S: IndexSeq>(s: Ghost<S>, n: usize, i: usize) {
    below_at_least(s, n, i + 1);
    distinct_all_at_most_once(s, n);
    pigeonhole_count_below(s, n, i);
    count_below_succ(s, n, i);
}

/// The pigeonhole principle for one index: `n` distinct indices below `n` hold `i < n`.
#[lemma]
#[requires(
    i < n
        && distinct::<S>(s, n)
        && forall(|j: USize| 0 <= j && j < n ==> S::at(s, j) < n)
)]
#[ensures(exists(|j: USize| 0 <= j && j < n && S::at(s, j) == i))]
pub fn index_occurs<S: IndexSeq>(s: Ghost<S>, n: usize, i: usize) {
    occurs_once(s, n, i);
    occurs(s, n);
}

/// The pigeonhole principle: `n` distinct indices below `n` hold every index below `m <= n`.
#[lemma]
#[thrust_macros::variant(m)]
#[requires(
    m <= n
        && distinct::<S>(s, n)
        && forall(|j: USize| 0 <= j && j < n ==> S::at(s, j) < n)
)]
#[ensures(
    forall(|i: Int| 0 <= i && i < m ==> exists(|j: USize| 0 <= j && j < n && S::at(s, j) == i))
)]
pub fn every_index_occurs<S: IndexSeq>(s: Ghost<S>, n: usize, m: usize) {
    if m > 0 {
        every_index_occurs(s, n, m - 1);
        index_occurs(s, n, m - 1);
    }
}

/// The inverse of a permutation is one: when `s` holds `n` distinct indices below `n` and `t` holds
/// `j` at the index `s` holds at `j`, for every `j < n`, `t` holds `n` distinct indices below `n`,
/// as each index below `n` is one `s` holds.
#[lemma]
#[requires(distinct::<S>(s, n) && forall(|j: USize| 0 <= j && j < n ==> S::at(s, j) < n))]
#[requires(forall(|j: USize| 0 <= j && j < n ==> T::at(t, S::at(s, j)) == j))]
#[ensures(distinct::<T>(t, n) && forall(|k: USize| 0 <= k && k < n ==> T::at(t, k) < n))]
pub fn inverse_permutation<S: IndexSeq, T: IndexSeq>(s: Ghost<S>, t: Ghost<T>, n: usize) {
    every_index_occurs(s, n, n);
}
