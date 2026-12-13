//! Sums over a sequence of indices (`IndexSeq`) and a sequence of weights: `weight_first` sums
//! the first `k` weights, `weight_at` the weights at the indices of the first `k` entries,
//! and the lemmas bound it, the last being `weight_at_le`, the subset-sum bound that
//! entries below `n` with no index twice weigh at most the first `n` weights.

use crate::thrust_models;
use thrust_models::model::{Int, Seq};
use thrust_models::{forall, Ghost};

use super::index_count::{distinct, l4_all, occ};
use super::{IndexSeq, USize};

/// The sum of the first `k` entries of `ts`.
#[thrust_macros::logic]
#[thrust_macros::variant(k)]
pub fn weight_first(ts: Seq<Int>, k: USize) -> Int {
    if k <= 0 { 0 } else { weight_first(ts, k - 1) + ts[k - 1] }
}

/// The sum of the entries of `ts` at the indices the first `k` entries of `s` hold.
#[thrust_macros::logic]
#[thrust_macros::variant(k)]
pub fn weight_at<S: IndexSeq>(ts: Seq<Int>, s: S, k: USize) -> Int {
    if k <= 0 { 0 } else { weight_at::<S>(ts, s, k - 1) + ts[S::at(s, k - 1)] }
}

/// As `weight_at`, over the entries whose index is below `b`.
#[thrust_macros::logic]
#[thrust_macros::variant(k)]
pub fn weight_below<S: IndexSeq>(ts: Seq<Int>, s: S, k: USize, b: USize) -> Int {
    if k <= 0 {
        0
    } else if S::at(s, k - 1) < b {
        weight_below::<S>(ts, s, k - 1, b) + ts[S::at(s, k - 1)]
    } else {
        weight_below::<S>(ts, s, k - 1, b)
    }
}

/// As `weight_at`, over the entries whose index is `x`.
#[thrust_macros::logic]
#[thrust_macros::variant(k)]
pub fn weight_of<S: IndexSeq>(ts: Seq<Int>, s: S, k: USize, x: USize) -> Int {
    if k <= 0 {
        0
    } else if S::at(s, k - 1) == x {
        weight_of::<S>(ts, s, k - 1, x) + ts[x]
    } else {
        weight_of::<S>(ts, s, k - 1, x)
    }
}

/// The weighted L3: a bound one higher adds the weight of the entries at the bound.
#[thrust_macros::lemma]
#[thrust_macros::variant(k)]
#[thrust_macros::ensures(weight_below::<S>(ts, s, k, b + 1) == weight_below::<S>(ts, s, k, b) + weight_of::<S>(ts, s, k, b))]
pub fn weight_l3<S: IndexSeq>(ts: Ghost<Seq<Int>>, s: Ghost<S>, k: usize, b: usize) {
    if k > 0 {
        weight_l3(ts, s, k - 1, b);
    }
}

/// An index with no entry has no weight, and one with at most one entry has at most its own, which
/// is not negative.
#[thrust_macros::lemma]
#[thrust_macros::variant(k)]
#[thrust_macros::requires(0 <= ts[x])]
#[thrust_macros::ensures(
    (occ::<S>(x, s, k) != 0 || weight_of::<S>(ts, s, k, x) == 0)
        && (occ::<S>(x, s, k) > 1 || weight_of::<S>(ts, s, k, x) <= (ts)[x])
)]
pub fn weight_of_le<S: IndexSeq>(ts: Ghost<Seq<Int>>, s: Ghost<S>, k: usize, x: usize) {
    if k > 0 {
        weight_of_le(ts, s, k - 1, x);
    }
}

/// No entry is below 0.
#[thrust_macros::lemma]
#[thrust_macros::variant(k)]
#[thrust_macros::requires(b == 0)]
#[thrust_macros::ensures(weight_below::<S>(ts, s, k, b) == 0)]
pub fn weight_l0<S: IndexSeq>(ts: Ghost<Seq<Int>>, s: Ghost<S>, k: usize, b: usize) {
    if k > 0 {
        weight_l0(ts, s, k - 1, b);
    }
}

/// The weighted L5 for two lists: when every index below `b` occurs at most once in the first `k1`
/// entries of `s1` and the first `k2` of `s2` together, their entries below `b` weigh at most the
/// first `b` entries of `ts`, none of which is negative.
#[thrust_macros::lemma]
#[thrust_macros::variant(b)]
#[thrust_macros::requires(forall(|x: USize| x < b ==> occ::<S>(x, s1, k1) + occ::<S>(x, s2, k2) <= 1))]
#[thrust_macros::requires(forall(|x: Int| !(0 <= x && x < b) || 0 <= (ts)[x]))]
#[thrust_macros::ensures(weight_below::<S>(ts, s1, k1, b) + weight_below::<S>(ts, s2, k2, b) <= weight_first(ts, b))]
pub fn weight_l5<S: IndexSeq>(
    ts: Ghost<Seq<Int>>,
    s1: Ghost<S>,
    k1: usize,
    s2: Ghost<S>,
    k2: usize,
    b: usize,
) {
    if b > 0 {
        weight_l5(ts, s1, k1, s2, k2, b - 1);
        weight_l3(ts, s1, k1, b - 1);
        weight_l3(ts, s2, k2, b - 1);
        weight_of_le(ts, s1, k1, b - 1);
        weight_of_le(ts, s2, k2, b - 1);
    } else {
        weight_l0(ts, s1, k1, b);
        weight_l0(ts, s2, k2, b);
    }
}

/// Entries all below `n` are all counted below `n`.
#[thrust_macros::lemma]
#[thrust_macros::variant(k)]
#[thrust_macros::requires(forall(|j: USize| !(0 <= j && j < k) || S::at(s, j) < n))]
#[thrust_macros::ensures(weight_below::<S>(ts, s, k, n) == weight_at::<S>(ts, s, k))]
pub fn weight_all_below<S: IndexSeq>(ts: Ghost<Seq<Int>>, s: Ghost<S>, k: usize, n: usize) {
    if k > 0 {
        weight_all_below(ts, s, k - 1, n);
    }
}

/// The subset-sum bound: the weights at the indices of the first `k1` entries of `s1` and the
/// first `k2` of `s2`, all below `n` and no index twice among them, sum to at most the first `n`
/// entries of `ts`, none of which is negative.
#[thrust_macros::lemma]
#[thrust_macros::requires(forall(|x: USize| occ::<S>(x, s1, k1) + occ::<S>(x, s2, k2) <= 1))]
#[thrust_macros::requires(forall(|j: USize| !(0 <= j && j < k1) || S::at(s1, j) < n))]
#[thrust_macros::requires(forall(|j: USize| !(0 <= j && j < k2) || S::at(s2, j) < n))]
#[thrust_macros::requires(forall(|x: Int| !(0 <= x && x < n) || 0 <= (ts)[x]))]
#[thrust_macros::ensures(weight_at::<S>(ts, s1, k1) + weight_at::<S>(ts, s2, k2) <= weight_first(ts, n))]
pub fn weight_at_le<S: IndexSeq>(
    ts: Ghost<Seq<Int>>,
    s1: Ghost<S>,
    k1: usize,
    s2: Ghost<S>,
    k2: usize,
    n: usize,
) {
    weight_l5(ts, s1, k1, s2, k2, n);
    weight_all_below(ts, s1, k1, n);
    weight_all_below(ts, s2, k2, n);
}

/// The weights at the indices of the first `k` entries of `s`, all below `n`, are not negative when
/// none of the first `n` entries of `ts` is.
#[thrust_macros::lemma]
#[thrust_macros::variant(k)]
#[thrust_macros::requires(forall(|j: USize| !(0 <= j && j < k) || S::at(s, j) < n))]
#[thrust_macros::requires(forall(|x: Int| !(0 <= x && x < n) || 0 <= (ts)[x]))]
#[thrust_macros::ensures(0 <= weight_at::<S>(ts, s, k))]
pub fn weight_at_nonneg<S: IndexSeq>(ts: Ghost<Seq<Int>>, s: Ghost<S>, k: usize, n: usize) {
    if k > 0 {
        weight_at_nonneg(ts, s, k - 1, n);
    }
}

/// `weight_at_le` for `k` distinct entries.
#[thrust_macros::lemma]
#[thrust_macros::requires(distinct::<S>(s, k))]
#[thrust_macros::requires(forall(|j: USize| !(0 <= j && j < k) || S::at(s, j) < n))]
#[thrust_macros::requires(forall(|x: Int| !(0 <= x && x < n) || 0 <= (ts)[x]))]
#[thrust_macros::ensures(weight_at::<S>(ts, s, k) <= weight_first(ts, n))]
pub fn weight_at_le_distinct<S: IndexSeq>(s: Ghost<S>, ts: Ghost<Seq<Int>>, k: usize, n: usize) {
    l4_all(s, k);
    weight_at_le(ts, s, k, s, 0, n);
}
