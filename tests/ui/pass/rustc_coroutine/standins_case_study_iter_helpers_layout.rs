//@check-pass
//@edition: 2024
//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables -A unused_parens
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=300
//@rustc-env: THRUST_VERIFY_ONLY=case_study::iter::Map::new,case_study::iter::Map::yields_entries_of,case_study::iter::Map::preservation_inv_of_stable_closure,case_study::iter::Map::produces_trans_at,case_study::iter::Map::next,case_study::iter::Map::produces_trans,case_study::iter::Map::produces_refl,case_study::iter::IterAllSpec::pre_all_step,case_study::iter::iter_all,case_study::iter::collect_index_vec,case_study::iter::collect_index_vec_result,rustc_index::idx::IdxRange::next,rustc_index::slice::IterEnumerated::next,rustc_index::bit_set::BitIter::next,case_study::iter::Filter::next,case_study::iter::Filter::next_at,case_study::iter::Filter::pre_all_step,rustc_index::idx::IdxRange::produces_refl,rustc_index::slice::IterEnumerated::produces_refl,rustc_index::bit_set::BitIter::produces_refl,case_study::iter::Filter::produces_refl
//@rustc-env: THRUST_TRY_SPECS=1 THRUST_SPLIT=1 THRUST_PCSAT_MEMORY=16g
// Generated root: the call graph of `layout()` reaches the functions of row standins this root selects; see README.md.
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
