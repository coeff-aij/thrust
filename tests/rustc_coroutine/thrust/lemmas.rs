//! The counting lemmas of stage 7 (README.md of the stage files): the permutation split of
//! `layout()`'s memory order. The counts and lemmas over a sequence of indices are the library's
//! (`tests/lib/index_count.rs`), which an `IndexVec<u32, I>` is through `Idx::index_logic`; the two
//! lemmas below state a fact about `Idx::index_is`, which only an `Idx` type has. `permutation_split`
//! gives that of `n` distinct indices at least `n - b` are at least `b`, and `every_index_occurs`,
//! the pigeonhole principle over the same counts, that `n` distinct indices below `n` hold every
//! index below `n`, which `univariant_biased`'s memory order needs.

use crate::thrust_models;
use thrust_models::model::Int;
use thrust_models::{forall, Ghost};

use crate::case_study::index_lib::{IndexSeq, USize};
use crate::rustc_index::{Idx, IndexVec};

pub use crate::case_study::index_lib::index_count::*;

/// An `Idx` value's index is not negative.
#[thrust_macros::lemma]
#[thrust_macros::ensures(I::index_logic(x) >= 0)]
fn index_logic_nonneg<I: Idx + thrust_models::Model>(x: I) {
    I::index_logic_is(&x);
}

/// The index of an entry of an `IndexVec<u32, I>` is the one `Idx::index_logic` gives.
#[thrust_macros::context]
impl<I: Idx + thrust_models::Model> IndexSeq for IndexVec<u32, I> {
    #[thrust_macros::logic]
    fn at(self, i: USize) -> USize {
        I::index_logic(self[i])
    }

    #[thrust_macros::law]
    fn at_nonneg(s: &IndexVec<u32, I>, i: USize) {
        thrust_macros::use_lemma!(forall(|x: I| index_logic_nonneg(x)));
    }
}

/// The other half of the permutation split: of `n` distinct indices below `n`, at most `n - b`
/// are at least `b`.
#[thrust_macros::lemma]
#[thrust_macros::requires(b <= n && distinct::<IndexVec<u32, I>>(s, n))]
#[thrust_macros::requires(forall(|p: USize, i: USize| 0 <= p && p < n && <I as Idx>::index_is(s[p], i) ==> i < n))]
#[thrust_macros::ensures(cnt_ge::<IndexVec<u32, I>>(s, n, b) <= n - b)]
pub fn permutation_split_le<I: Idx + thrust_models::Model>(s: Ghost<IndexVec<u32, I>>, n: usize, b: usize) {
    below_at_least(s, n, b);
    l6(s, n, b);
}

/// `distinct` from injectivity stated by `index_is`, as univariant's `arbitrary_of` states it.
#[thrust_macros::lemma]
#[thrust_macros::requires(
    forall(|k: USize, k2: USize, i: USize|
        0 <= k && k < n && 0 <= k2 && k2 < n && !(k == k2) && <I as Idx>::index_is(s[k], i) ==> !<I as Idx>::index_is(s[k2], i))
)]
#[thrust_macros::ensures(distinct::<IndexVec<u32, I>>(s, n))]
pub fn distinct_of_injective<I: Idx + thrust_models::Model>(s: Ghost<IndexVec<u32, I>>, n: usize) {
}
