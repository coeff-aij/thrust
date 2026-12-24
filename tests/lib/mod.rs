//! Lemma libraries that do not depend on the type that uses them. A sequence of indices is
//! anything that implements `IndexSeq`; `index_count` counts and `index_weight` sums over it, and
//! `index_sum` sums its indices.
//! A crate includes this file with `#[path]` and the modules it needs.

use thrust_macros::{ensures, law};
use crate::thrust_models;

pub mod index_count;
pub mod index_weight;
pub mod index_sum;

/// The model of `usize` and `u64`, which carries its width while `THRUST_CHECK_OVERFLOW` is set.
#[cfg(not(thrust_check_overflow))]
pub type USize = thrust_models::model::UInt;
#[cfg(thrust_check_overflow)]
pub type USize = thrust_models::model::UIntN<64>;

/// A sequence whose entries each hold an index, as a vector of indices of a client type does:
/// `at(s, i)` is the index entry `i` of `s` holds.
pub trait IndexSeq: thrust_models::Model {
    #[thrust_macros::logic]
    fn at(self, i: USize) -> USize;

    /// An index is not negative, which a generic proof cannot read off the result type of `at`.
    #[law]
    #[ensures(Self::at(*s, i) >= 0)]
    fn at_nonneg(s: &Self, i: USize);
}
