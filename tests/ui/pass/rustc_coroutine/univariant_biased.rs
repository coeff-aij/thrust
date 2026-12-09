//@check-pass
//@edition: 2024
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=300
//@rustc-env: THRUST_VERIFY_ONLY=rustc_abi::layout::LayoutCalculator::univariant_biased,case_study::iter::Map::preservation_inv_of_stable_closure,rustc_abi::layout::LayoutCalculator::fields_ok_of_layout_pre,rustc_index::slice::IndexSlice::index,case_study::iter::Map::new,case_study::iter::collect_index_vec,case_study::lemmas::every_index_occurs,rustc_abi::Niche::available,rustc_abi::Primitive::size,rustc_index::slice::IndexSlice::indices,rustc_index::slice::IndexSlice::len,rustc_index::vec::IndexVec::deref,rustc_index::idx::IdxRange::new,case_study::lemmas::index_occurs,case_study::lemmas::below_at_least,case_study::lemmas::l3,case_study::lemmas::l4_all,case_study::lemmas::l5,case_study::lemmas::occurs,case_study::lemmas::l0,case_study::lemmas::absent,case_study::lemmas::all_below,case_study::lemmas::l4,rustc_index::idx::IdxRange::next,rustc_index::slice::IterEnumerated::next,rustc_index::bit_set::BitIter::next,case_study::iter::Map::next,case_study::iter::Filter::next,case_study::iter::Filter::next_at,case_study::iter::Filter::pre_all_step
//@rustc-env: THRUST_TRY_SPECS=1 THRUST_SPLIT=1 THRUST_CALL_RESULT_DIRECT=1
// Generated root: the call graph of `layout()` reaches `rustc_abi::layout::LayoutCalculator::univariant_biased`; see README.md.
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
