//! The weight of a selection of indices, as the library's sums (`tests/lib/index_weight.rs`) bound
//! it: when two sequences of indices hold no index twice, in each and between them, the entries of a
//! non-negative weight sequence at those indices sum to at most the whole sum (`weight_at_le`, the
//! subset-sum bound; `weight_at_le_distinct` for one). The two items here are stated over the
//! entries of an `IndexVec<u32, I>` themselves, so they are not the library's. A bit iterator's
//! `produces` states that the indices of one `visited` sequence are pairwise distinct, which
//! `lemmas::distinct_of_injective` turns into the `distinct` this bound needs.

use crate::thrust_models;
use thrust_models::model::{Int, Seq};
use thrust_models::{forall, Ghost};

pub use crate::case_study::index_lib::index_weight::*;
use crate::rustc_index::{Idx, IndexVec};

/// A list whose first `k` entries are those of a shorter list weighs the same over them: the sums
/// before and after appending an entry agree on the entries both hold.
#[thrust_macros::lemma]
#[thrust_macros::variant(k)]
#[thrust_macros::requires(k <= old.len() && k <= new.len())]
#[thrust_macros::requires(forall(|j: Int| !(0 <= j && j < k) || new[j] == old[j]))]
#[thrust_macros::ensures(
    weight_at::<IndexVec<u32, I>>(ts, new, k) == weight_at::<IndexVec<u32, I>>(ts, old, k)
)]
pub fn weight_at_common_prefix<I: Idx + thrust_models::Model>(ts: Ghost<Seq<Int>>, old: Ghost<IndexVec<u32, I>>, new: Ghost<IndexVec<u32, I>>, k: usize) {
    if k > 0 {
        weight_at_common_prefix(ts, old, new, k - 1);
    }
}

// The fail twin of the weights root sets this cfg: `weight_at_le_distinct` with the proof of
// `weight_at_le` and without its requirement that no index occurs twice, under which an index
// counted twice can exceed the sum.
#[cfg(thrust_weights_fail)]
#[thrust_macros::lemma]
#[thrust_macros::requires(forall(|j: Int| !(0 <= j && j < k) || I::index_logic(s[j]) < n))]
#[thrust_macros::requires(forall(|x: Int| !(0 <= x && x < n) || 0 <= ts[x]))]
#[thrust_macros::ensures(weight_at::<IndexVec<u32, I>>(ts, s, k) <= weight_first(ts, n))]
pub fn weight_at_le_repeated<I: Idx + thrust_models::Model>(ts: Ghost<Seq<Int>>, s: Ghost<IndexVec<u32, I>>, k: usize, n: usize) {
    weight_l5(ts, s, k, s, 0, n);
    weight_all_below(ts, s, k, n);
}

