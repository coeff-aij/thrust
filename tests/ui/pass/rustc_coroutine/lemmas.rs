//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=300 THRUST_TRY_SPECS=1
//@rustc-env: THRUST_VERIFY_ONLY=split,case_study::index_lib::index_count::permutation_split,case_study::index_lib::index_count::absent,case_study::index_lib::index_count::count_below_zero,case_study::index_lib::index_count::count_below_succ,case_study::index_lib::index_count::distinct_all_at_most_once,case_study::index_lib::index_count::pigeonhole_count_below,case_study::index_lib::index_count::count_below_ge_total
// The permutation split as `layout()` uses it (`split`), over the counting lemmas of
// tests/lib/index_count.rs (`permutation_split` and the lemmas it calls), which `split` runs at its
// instances and the root therefore checks too. The code is the module tree under
// tests/rustc_coroutine/.
#![feature(new_range_api)]

use lemmas::{cnt_ge, distinct};
use thrust_macros::{ensures, lemma, requires};
#[path = "../../../rustc_coroutine/compiler/rustc_hashes/src/lib.rs"]
pub mod rustc_hashes;
#[path = "../../../rustc_coroutine/compiler/rustc_index/src/lib.rs"]
pub mod rustc_index;
#[path = "../../../rustc_coroutine/compiler/rustc_abi/src/lib.rs"]
pub mod rustc_abi;
#[path = "../../../rustc_coroutine/thrust/mod.rs"]
pub mod case_study;

fn main() {}

use case_study::lemmas;
use rustc_index::IndexVec;
use thrust_models::Ghost;

// Of `n` distinct indices, at least `n - b` are at least `b`.
#[lemma]
#[requires(b <= n && distinct::<IndexVec<u32, u32>>(s, n))]
#[ensures(cnt_ge::<IndexVec<u32, u32>>(s, n, b) >= n - b)]
fn split(s: Ghost<IndexVec<u32, u32>>, n: usize, b: usize) {
    lemmas::permutation_split(s, n, b);
}
