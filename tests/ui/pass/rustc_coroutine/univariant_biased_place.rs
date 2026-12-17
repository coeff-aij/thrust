//@check-pass
//@edition: 2024
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=300 THRUST_TRY_SPECS=1
//@rustc-env: THRUST_VERIFY_ONLY=rustc_abi::layout::LayoutCalculator::univariant_biased_place,rustc_abi::layout::LayoutCalculator::fields_ok_of_layout_pre,rustc_abi::layout::niche_ends_by_unfold,rustc_abi::layout::pack_lowers,rustc_abi::layout::LayoutCalculator::weighs_bound_of_unfolded,rustc_abi::layout::LayoutCalculator::arbitrary_of_of_order_ok,rustc_abi::layout::LayoutCalculator::univariant_biased_post_of_conjuncts,rustc_abi::layout::align_max_at_permutation,rustc_abi::layout::align_max_at_ub,rustc_abi::layout::align_max_at_lub,rustc_abi::layout::align_max_first_ub,rustc_abi::layout::align_max_first_lub,rustc_abi::layout::LayoutCalculator::size_unbiased_of_placed
//@rustc-env: THRUST_SPLIT=4 THRUST_SPLIT_GOALS=1 THRUST_CALL_RESULT_DIRECT=1
// `univariant_biased` from the field placement on, `univariant_biased_place` (rewrites.md R24: the
// `place_fields` call, the size check and the `Ok` of the layout), against the contract the
// `univariant_biased.rs` root takes it on, with the lemmas it uses (`fields_ok_of_layout_pre`,
// which the univariant_biased root also checks, and the lemmas no other root checks);
// `place_fields`, `univariant_biased_finish` and the other lemmas are trusted on their contracts,
// which the place_fields, univariant_biased, place_field and weights roots verify.
// The code is the module tree under tests/rustc_coroutine/; this file selects the stage.
// Each goal is solved with the clauses it depends on (`THRUST_SPLIT_GOALS`).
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
