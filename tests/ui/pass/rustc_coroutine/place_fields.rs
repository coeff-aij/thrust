//@ignore-on-host: parked, the loop invariant's goals at the entry and on two body paths get no answer or exceed 8 GB (see README.md)
//@check-pass
//@edition: 2024
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=300
//@rustc-env: THRUST_VERIFY_ONLY=rustc_abi::layout::LayoutCalculator::place_fields,rustc_index::vec::{impl}::into_iter,rustc_index::slice::IndexSlice::index,case_study::weights::weight_at_le_distinct,rustc_abi::LayoutData::is_unsized,rustc_abi::layout::LayoutCalculator::place_field,rustc_index::slice::IndexSlice::len,rustc_index::vec::IndexVec::deref,rustc_index::slice::IndexSlice::index_mut,rustc_index::vec::IndexVec::deref_mut,rustc_abi::Size::checked_add,rustc_abi::layout::LayoutCalculator::offer_niche,rustc_abi::Niche::available,rustc_abi::Primitive::size,rustc_abi::Size::from_bytes,case_study::lemmas::l4_all,case_study::weights::weight_at_le,case_study::weights::weight_all_below,case_study::weights::weight_l5,case_study::weights::weight_l0,case_study::weights::weight_l3,case_study::weights::weight_of_le,case_study::lemmas::absent
//@rustc-env: THRUST_TRY_SPECS=1 THRUST_SPLIT=1 THRUST_SPLIT_GOALS=1
// Generated root: the call graph of `layout()` reaches `rustc_abi::layout::LayoutCalculator::place_fields`; see README.md.
// Parked: its goals are not all answered yet, so the ui suite does not run this root.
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
