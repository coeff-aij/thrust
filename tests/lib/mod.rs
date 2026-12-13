//! Lemma libraries that do not depend on the type that uses them. A sequence of indices is
//! anything that implements `IndexSeq`; `index_count` counts and `index_weight` sums over it.
//! A crate includes this file with `#[path]` and the modules it needs.

use crate::thrust_models;

pub mod index_count;
pub mod index_weight;

/// The model of `usize` and `u64`, which carries its width while `THRUST_INT_RANGE` is set.
#[cfg(not(thrust_int_range))]
pub type USize = thrust_models::model::UInt;
#[cfg(thrust_int_range)]
pub type USize = thrust_models::model::UIntN<64>;

/// A sequence whose entries each hold an index, as a vector of indices of a client type does:
/// `at(s, i)` is the index entry `i` of `s` holds.
#[thrust_macros::context]
pub trait IndexSeq: thrust_models::Model {
    #[thrust_macros::logic]
    fn at(self, i: USize) -> USize;

    /// An index is not negative, which a generic proof cannot read off the result type of `at`.
    #[thrust_macros::law]
    #[thrust_macros::ensures(Self::at(*s, i) >= 0)]
    fn at_nonneg(s: &Self, i: USize);
}
