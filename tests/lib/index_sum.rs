//! The sum of the indices of a sequence of indices (`IndexSeq`) that is a permutation of `0..n`:
//! `permutation_sum` states that they sum to `0 + 1 + ... + (n - 1)`, as `std.rs`'s `seq_sum` of a
//! sequence holding the indices in order and of one holding `0..n`. A permutation is `n` distinct
//! indices below `n`, which hold each index below `n` once (`occurs_once`), as Why3's `seq.Permut`
//! and Creusot's `Seq::permut` define a permutation by the count of each element. The sums are
//! `index_weight`'s, with each index its own weight.
#![allow(thrust::repeated_formula, reason = "the repeated formulas are not named by predicates yet: a predicate changes the emitted clauses, so naming them is left to a change checked with the solver")]

use thrust_macros::{ensures, lemma, logic, requires};
use crate::thrust_models;
use thrust_models::model::{Int, Seq};
use thrust_models::{forall, Ghost};

use super::index_count::{distinct, occ, occurs_once};
use super::{IndexSeq, USize};

/// The sum of the indices below `b` that the first `k` entries of `s` hold.
#[logic]
#[thrust_macros::variant(k)]
pub fn index_sum_below<S: IndexSeq>(s: S, k: USize, b: USize) -> Int {
    if k <= 0 {
        0
    } else if S::at(s, k - 1) < b {
        index_sum_below::<S>(s, k - 1, b) + S::at(s, k - 1)
    } else {
        index_sum_below::<S>(s, k - 1, b)
    }
}

/// As `index_sum_below`, over the entries whose index is `x`.
#[logic]
#[thrust_macros::variant(k)]
pub fn index_sum_of<S: IndexSeq>(s: S, k: USize, x: USize) -> Int {
    if k <= 0 {
        0
    } else if S::at(s, k - 1) == x {
        index_sum_of::<S>(s, k - 1, x) + x
    } else {
        index_sum_of::<S>(s, k - 1, x)
    }
}

/// A bound one higher adds the entries at the bound.
#[lemma]
#[thrust_macros::variant(k)]
#[ensures(
    index_sum_below::<S>(s, k, b + 1) == index_sum_below::<S>(s, k, b) + index_sum_of::<S>(s, k, b)
)]
pub fn index_sum_below_succ<S: IndexSeq>(s: Ghost<S>, k: usize, b: usize) {
    if k > 0 {
        index_sum_below_succ(s, k - 1, b);
    }
}

/// An index with no entry adds nothing, and one with one entry adds itself.
#[lemma]
#[thrust_macros::variant(k)]
#[ensures(
    (occ::<S>(x, s, k) != 0 || index_sum_of::<S>(s, k, x) == 0)
    && (occ::<S>(x, s, k) != 1 || index_sum_of::<S>(s, k, x) == x)
)]
pub fn index_sum_of_once<S: IndexSeq>(s: Ghost<S>, k: usize, x: usize) {
    if k > 0 {
        index_sum_of_once(s, k - 1, x);
    }
}

/// No index is below 0.
#[lemma]
#[thrust_macros::variant(k)]
#[requires(b == 0)]
#[ensures(index_sum_below::<S>(s, k, b) == 0)]
pub fn index_sum_below_zero<S: IndexSeq>(s: Ghost<S>, k: usize, b: usize) {
    if k > 0 {
        index_sum_below_zero(s, k - 1, b);
    }
}

/// Entries all below `n` are all summed below `n`, and so is `m`, which holds their indices.
#[lemma]
#[thrust_macros::variant(k)]
#[requires(forall(|j: USize| 0 <= j && j < k ==> S::at(s, j) < n && m[j] == S::at(s, j)))]
#[ensures(crate::seq_sum(m, k) == index_sum_below::<S>(s, k, n))]
pub fn index_sum_all_below<S: IndexSeq>(s: Ghost<S>, m: Ghost<Seq<USize>>, k: usize, n: usize) {
    if k > 0 {
        index_sum_all_below(s, m, k - 1, n);
    }
}

/// The indices below `b <= n` of a permutation of `0..n` sum to the first `b` entries of `r`,
/// which holds `0..n`.
#[lemma]
#[thrust_macros::variant(b)]
#[requires(b <= n && distinct::<S>(s, n) && forall(|j: USize| 0 <= j && j < n ==> S::at(s, j) < n))]
#[requires(forall(|i: USize| 0 <= i && i < n ==> r[i] == i))]
#[ensures(index_sum_below::<S>(s, n, b) == crate::seq_sum(r, b))]
pub fn permutation_sum_below<S: IndexSeq>(s: Ghost<S>, r: Ghost<Seq<USize>>, n: usize, b: usize) {
    if b > 0 {
        permutation_sum_below(s, r, n, b - 1);
        index_sum_below_succ(s, n, b - 1);
        occurs_once(s, n, b - 1);
        index_sum_of_once(s, n, b - 1);
    } else {
        index_sum_below_zero(s, n, b);
    }
}

/// The indices of a permutation of `0..n` sum to `0 + 1 + ... + (n - 1)`: `m` holds them in
/// order and `r` holds `0..n`.
#[lemma]
#[requires(distinct::<S>(s, n) && forall(|j: USize| 0 <= j && j < n ==> S::at(s, j) < n))]
#[requires(forall(|j: USize| 0 <= j && j < n ==> m[j] == S::at(s, j)))]
#[requires(forall(|i: USize| 0 <= i && i < n ==> r[i] == i))]
#[ensures(crate::seq_sum(m, n) == crate::seq_sum(r, n))]
pub fn permutation_sum<S: IndexSeq>(
    s: Ghost<S>,
    n: usize,
    m: Ghost<Seq<USize>>,
    r: Ghost<Seq<USize>>,
) {
    index_sum_all_below(s, m, n, n);
    permutation_sum_below(s, r, n, n);
}
