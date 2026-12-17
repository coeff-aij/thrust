//@check-pass
//@edition: 2024
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=300 THRUST_TRY_SPECS=1
//@rustc-env: THRUST_VERIFY_ONLY=rustc_abi::layout::LayoutCalculator::place_fields,rustc_abi::layout::LayoutCalculator::field_wf_of_fields_ok,rustc_abi::layout::LayoutCalculator::weight_at_le_of_order_ok,rustc_abi::layout::LayoutCalculator::field_weight_is,rustc_abi::layout::LayoutCalculator::field_size_align_is,rustc_abi::layout::placed_at_unfold,rustc_abi::layout::align_max_at_unfold,rustc_abi::layout::LayoutCalculator::none_misplaced_of_placed,rustc_abi::layout::LayoutCalculator::end_niche_of_placed,rustc_abi::layout::LayoutCalculator::weights_nonneg,rustc_abi::layout::niche_sized,rustc_abi::layout::no_niche_ends_by
//@rustc-env: THRUST_SPLIT=1 THRUST_SPLIT_GOALS=1
// `univariant_biased`'s field loop, `place_fields` (rewrites.md R19), with its invariant over the
// loop's history, against the contract `univariant_biased` reads it by, and the lemmas it uses
// (`niche_sized` and `no_niche_ends_by`, which the place_field root also checks, and the lemmas no
// other root checks); `place_field`, `pow2_pos`, the lemmas of thrust/weights.rs and
// `weight_seq_nth` are trusted on their contracts, which the place_field, weights and layout roots
// verify.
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
