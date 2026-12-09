//@check-pass
//@edition: 2024
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=300 THRUST_TRY_SPECS=1
//@rustc-env: THRUST_VERIFY_ONLY=rustc_abi::layout::sum_occurring_step,rustc_abi::layout::sum_at_last,rustc_abi::layout::sum_occurring_none,rustc_abi::layout::sum_at_occurring_last,rustc_abi::layout::cnt_lt_le,rustc_abi::layout::below_of_counted,rustc_abi::layout::sum_at_occurring_counted,rustc_abi::layout::sum_at_occurring,rustc_abi::layout::sum_occurring_le,rustc_abi::layout::sum_at_le
//@rustc-env: THRUST_SPLIT=1 THRUST_SPLIT_GOALS=1
// The permutation sum of layout.rs, which bounds the weight of the fields `univariant_biased`'s
// field loop has placed, in memory order, by the weight of all the fields: `sum_at_le` and the
// lemmas its induction uses, over the counting functions of thrust/lemmas.rs.
// The code is the module tree under tests/rustc_coroutine/; this file selects the lemmas.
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
