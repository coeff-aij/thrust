//@ignore-on-host: parked, two goals of its body get no answer; univariant_biased takes it on its contract (see README.md)
//@check-pass
//@edition: 2024
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=300
//@rustc-env: THRUST_VERIFY_ONLY=rustc_abi::layout::LayoutCalculator::univariant_biased_place,rustc_abi::layout::LayoutCalculator::fields_ok_of_layout_pre,rustc_abi::layout::LayoutCalculator::univariant_biased_finish,rustc_index::vec::IndexVec::from_elem,rustc_index::slice::IndexSlice::len,case_study::iter::Filter::next,rustc_index::slice::IndexSlice::index,rustc_index::vec::IndexVec::deref,case_study::iter::Filter::new,case_study::iter::iter_enumerated_trusted,rustc_abi::layout::arbitrary_parts,rustc_abi::layout::order_pair,rustc_abi::layout::simple::LayoutData::scalar_pair,case_study::iter::iter_all,rustc_index::idx::IdxRange::produces_refl,rustc_index::slice::IterEnumerated::produces_refl,rustc_index::bit_set::BitIter::produces_refl,case_study::iter::Map::produces_refl,case_study::iter::Filter::produces_refl,case_study::iter::IterAllSpec::pre_all_step,rustc_index::idx::IdxRange::next,rustc_index::slice::IterEnumerated::next,rustc_index::bit_set::BitIter::next,case_study::iter::Map::next,rustc_abi::Niche::available,rustc_abi::Niche::from_scalar,rustc_abi::Scalar::align,rustc_abi::Scalar::size,rustc_abi::Primitive::size,rustc_abi::Primitive::align,case_study::iter::Filter::next_at,case_study::iter::Filter::pre_all_step
//@rustc-env: THRUST_TRY_SPECS=1 THRUST_SPLIT=1 THRUST_CALL_RESULT_DIRECT=1
// Generated root: the call graph of `layout()` reaches `rustc_abi::layout::LayoutCalculator::univariant_biased_place`; see README.md.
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
