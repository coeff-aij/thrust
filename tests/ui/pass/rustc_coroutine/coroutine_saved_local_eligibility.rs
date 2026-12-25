//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=300
//@rustc-env: THRUST_VERIFY_ONLY=rustc_abi::layout::coroutine::coroutine_saved_local_eligibility,rustc_index::slice::IndexSlice::index_mut,rustc_index::vec::IndexVec::deref_mut,rustc_index::bit_set::DenseBitSet::insert,rustc_index::vec::{impl}::into_iter,rustc_index::bit_set::BitIter::next,rustc_index::idx::IdxRange::next,rustc_index::slice::IndexSlice::index,rustc_index::slice::IterEnumerated::next,rustc_index::vec::IndexVec::deref,rustc_index::bit_set::BitMatrix::count,rustc_index::bit_set::BitMatrix::iter,rustc_index::bit_set::DenseBitSet::contains,rustc_index::bit_set::DenseBitSet::insert_all,rustc_index::bit_set::DenseBitSet::iter,rustc_index::bit_set::DenseBitSet::new_empty,rustc_index::slice::IndexSlice::iter_mut,rustc_index::slice::IndexSlice::len,rustc_index::idx::IdxRange::new,rustc_index::bit_set::BitMatrix::range,rustc_index::bit_set::row_cols_below,rustc_index::slice::IndexSlice::from_raw,rustc_index::slice::IndexSlice::from_raw_mut
//@rustc-env: THRUST_TRY_SPECS=1 THRUST_SPLIT=1 THRUST_SPLIT_GOALS=1
// Generated root: the call graph of `layout()` reaches `rustc_abi::layout::coroutine::coroutine_saved_local_eligibility`; see README.md.
#![feature(new_range_api)]

#[path = "../../../rustc_coroutine/compiler/rustc_hashes/src/lib.rs"]
pub mod rustc_hashes;
#[path = "../../../rustc_coroutine/compiler/rustc_index/src/lib.rs"]
pub mod rustc_index;
#[path = "../../../rustc_coroutine/compiler/rustc_abi/src/lib.rs"]
pub mod rustc_abi;
#[path = "../../../rustc_coroutine/thrust/mod.rs"]
pub mod case_study;

fn main() {}
