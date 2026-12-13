//! Counting over a sequence of indices (`IndexSeq`): how many entries of the first `k` hold the
//! index `x`, an index below `b` or at least `b`, the lemmas that relate these counts by
//! induction, `permutation_split` (of `n` distinct indices at least `n - b` are at least `b`)
//! and the pigeonhole principle `every_index_occurs` (`n` distinct indices below `n` hold every
//! index below `n`).

use crate::thrust_models;
use thrust_models::model::Int;
use thrust_models::{exists, forall, Ghost};

use super::{IndexSeq, USize};

/// The entries among the first `k` of `s` whose index is `x`.
#[thrust_macros::logic]
#[thrust_macros::variant(k)]
pub fn occ<S: IndexSeq>(x: USize, s: S, k: USize) -> USize {
    if k <= 0 {
        0
    } else {
        occ::<S>(x, s, k - 1) + if S::at(s, k - 1) == x { 1 } else { 0 }
    }
}

/// The entries among the first `k` of `s` whose index is below `b`.
#[thrust_macros::logic]
#[thrust_macros::variant(k)]
pub fn cnt_lt<S: IndexSeq>(s: S, k: USize, b: USize) -> USize {
    if k <= 0 {
        0
    } else {
        cnt_lt::<S>(s, k - 1, b) + if S::at(s, k - 1) < b { 1 } else { 0 }
    }
}

/// The entries among the first `k` of `s` whose index is at least `b`.
#[thrust_macros::logic]
#[thrust_macros::variant(k)]
pub fn cnt_ge<S: IndexSeq>(s: S, k: USize, b: USize) -> USize {
    if k <= 0 {
        0
    } else {
        cnt_ge::<S>(s, k - 1, b) + if S::at(s, k - 1) >= b { 1 } else { 0 }
    }
}

/// The first `k` entries of `s` have distinct indices.
#[thrust_macros::predicate]
pub fn distinct<S: IndexSeq>(s: S, k: USize) -> bool {
    forall(|i: USize, j: USize| {
        !(0 <= i && i < j && j < k) || S::at(s, i) != S::at(s, j)
    })
}

/// L3: an index bound one higher counts the entries at the bound as well.
#[thrust_macros::lemma]
#[thrust_macros::variant(k)]
#[thrust_macros::ensures(cnt_lt::<S>(s, k, b + 1) == cnt_lt::<S>(s, k, b) + occ::<S>(b, s, k))]
pub fn l3<S: IndexSeq>(s: Ghost<S>, k: usize, b: usize) {
    if k > 0 {
        l3(s, k - 1, b);
    }
}

/// The index of entry `k` does not occur among the first `j <= k` when the first `k + 1` are
/// distinct.
#[thrust_macros::lemma]
#[thrust_macros::variant(j)]
#[thrust_macros::requires(j <= k && distinct::<S>(s, k + 1))]
#[thrust_macros::ensures(occ::<S>(S::at(s, k), s, j) == 0)]
pub fn absent<S: IndexSeq>(s: Ghost<S>, k: usize, j: usize) {
    if j > 0 {
        absent(s, k, j - 1);
    }
}

/// L4 for every index: distinct entries hold each index at most once.
#[thrust_macros::lemma]
#[thrust_macros::variant(k)]
#[thrust_macros::requires(distinct::<S>(s, k))]
#[thrust_macros::ensures(forall(|x: USize| occ::<S>(x, s, k) <= 1))]
pub fn l4_all<S: IndexSeq>(s: Ghost<S>, k: usize) {
    if k > 0 {
        l4_all(s, k - 1);
        absent(s, k - 1, k - 1);
    }
}

/// L4 for one index.
#[thrust_macros::lemma]
#[thrust_macros::requires(distinct::<S>(s, k))]
#[thrust_macros::ensures(occ::<S>(x, s, k) <= 1)]
pub fn l4<S: IndexSeq>(x: usize, s: Ghost<S>, k: usize) {
    l4_all(s, k);
}

/// No index is below 0.
#[thrust_macros::lemma]
#[thrust_macros::variant(k)]
#[thrust_macros::requires(b == 0)]
#[thrust_macros::ensures(cnt_lt::<S>(s, k, b) == 0)]
pub fn l0<S: IndexSeq>(s: Ghost<S>, k: usize, b: usize) {
    if k > 0 {
        l0(s, k - 1, b);
    }
}

/// L5, the pigeonhole bound: when every index below `b` occurs at most once, at most `b`
/// entries are below `b`.
#[thrust_macros::lemma]
#[thrust_macros::variant(b)]
#[thrust_macros::requires(forall(|x: USize| x < b ==> occ::<S>(x, s, n) <= 1))]
#[thrust_macros::ensures(cnt_lt::<S>(s, n, b) <= b)]
pub fn l5<S: IndexSeq>(s: Ghost<S>, n: usize, b: usize) {
    if b > 0 {
        l5(s, n, b - 1);
        l3(s, n, b - 1);
    } else {
        l0(s, n, b);
    }
}

/// L6: every entry is below `b` or at least `b`.
#[thrust_macros::lemma]
#[thrust_macros::variant(k)]
#[thrust_macros::ensures(cnt_lt::<S>(s, k, b) + cnt_ge::<S>(s, k, b) == k)]
pub fn l6<S: IndexSeq>(s: Ghost<S>, k: usize, b: usize) {
    if k > 0 {
        l6(s, k - 1, b);
    }
}

/// The permutation split: of `n` distinct indices, at least `n - b` are at least `b`.
#[thrust_macros::lemma]
#[thrust_macros::requires(b <= n && distinct::<S>(s, n))]
#[thrust_macros::ensures(cnt_ge::<S>(s, n, b) >= n - b)]
pub fn permutation_split<S: IndexSeq>(s: Ghost<S>, n: usize, b: usize) {
    l4_all(s, n);
    l5(s, n, b);
    l6(s, n, b);
}

/// Entries all below `b` are all counted below `b`.
#[thrust_macros::lemma]
#[thrust_macros::variant(k)]
#[thrust_macros::requires(forall(|j: USize| !(0 <= j && j < k) || S::at(s, j) < b))]
#[thrust_macros::ensures(cnt_lt::<S>(s, k, b) == k)]
pub fn all_below<S: IndexSeq>(s: Ghost<S>, k: usize, b: usize) {
    if k > 0 {
        all_below(s, k - 1, b);
    }
}

/// Of `n` distinct indices below `n`, at least `b <= n` are below `b`: going down from `b = n`,
/// each index the bound drops holds at most one entry.
#[thrust_macros::lemma]
#[thrust_macros::variant(n - b)]
#[thrust_macros::requires(
    b <= n
        && distinct::<S>(s, n)
        && forall(|j: USize| !(0 <= j && j < n) || S::at(s, j) < n)
)]
#[thrust_macros::ensures(cnt_lt::<S>(s, n, b) >= b)]
pub fn below_at_least<S: IndexSeq>(s: Ghost<S>, n: usize, b: usize) {
    if b < n {
        below_at_least(s, n, b + 1);
        l3(s, n, b);
        l4(b, s, n);
    } else {
        all_below(s, n, b);
    }
}

/// An index that the first `k` entries count is the index of one of them.
#[thrust_macros::lemma]
#[thrust_macros::variant(k)]
#[thrust_macros::ensures(
    occ::<S>(x, s, k) >= 1 ==> exists(|j: USize| 0 <= j && j < k && S::at(s, j) == x)
)]
pub fn occurs<S: IndexSeq>(x: usize, s: Ghost<S>, k: usize) {
    if k > 0 {
        occurs(x, s, k - 1);
    }
}

/// The pigeonhole principle for one index: `n` distinct indices below `n` hold `i < n`, as at
/// least `i + 1` of them are below `i + 1` and at most `i` below `i`.
#[thrust_macros::lemma]
#[thrust_macros::requires(
    i < n
        && distinct::<S>(s, n)
        && forall(|j: USize| !(0 <= j && j < n) || S::at(s, j) < n)
)]
#[thrust_macros::ensures(exists(|j: USize| 0 <= j && j < n && S::at(s, j) == i))]
pub fn index_occurs<S: IndexSeq>(s: Ghost<S>, n: usize, i: usize) {
    below_at_least(s, n, i + 1);
    l4_all(s, n);
    l5(s, n, i);
    l3(s, n, i);
    occurs(i, s, n);
}

/// The pigeonhole principle: `n` distinct indices below `n` hold every index below `m <= n`.
#[thrust_macros::lemma]
#[thrust_macros::variant(m)]
#[thrust_macros::requires(
    m <= n
        && distinct::<S>(s, n)
        && forall(|j: USize| !(0 <= j && j < n) || S::at(s, j) < n)
)]
#[thrust_macros::ensures(
    forall(|i: Int| !(0 <= i && i < m) || exists(|j: USize| 0 <= j && j < n && S::at(s, j) == i))
)]
pub fn every_index_occurs<S: IndexSeq>(s: Ghost<S>, n: usize, m: usize) {
    if m > 0 {
        every_index_occurs(s, n, m - 1);
        index_occurs(s, n, m - 1);
    }
}

