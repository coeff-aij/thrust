//@compile-flags: -Adead_code -C debug-assertions=off
//@no-rustfix
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=300 THRUST_TRY_SPECS=1
//@rustc-env: THRUST_VERIFY_ONLY=count_below_ge_total_off_by_one,split_le_off_by_one,occurs_one_more
//@rustc-env: THRUST_SPLIT=1 THRUST_SPLIT_GOALS=1
// The fail twin of the counting lemmas of thrust/lemmas.rs. The code is the module tree under
// tests/rustc_coroutine/; this file selects only the twins below, which call the lemmas on their
// contracts.
#![feature(new_range_api)]

use lemmas::{cnt_ge, cnt_lt, distinct};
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
use case_study::USize;
use rustc_index::{Idx, IndexVec};
use thrust_models::model::Int;
use thrust_models::{exists, forall, Ghost};

// Of `n` distinct indices, at least `n - b` are at least `b`.
#[lemma]
#[requires(b <= n && distinct::<IndexVec<u32, u32>>(s, n))]
#[ensures(cnt_ge::<IndexVec<u32, u32>>(s, n, b) >= n - b)]
fn split(s: Ghost<IndexVec<u32, u32>>, n: usize, b: usize) {
    lemmas::permutation_split(s, n, b);
}

// The fail twins, each a lemma of thrust/lemmas.rs with its proof unchanged and its statement
// false: `count_below_ge_total` (the induction on `k`) one too large, false at `k == 0`, `permutation_split_le` and
// `every_index_occurs` below. Only the twins are selected, one part per goal, so each is refuted
// on its own; the pass root checks the lemmas they call.
#[lemma]
#[thrust_macros::variant(k)]
#[ensures(cnt_lt::<IndexVec<u32, u32>>(s, k, b) + cnt_ge::<IndexVec<u32, u32>>(s, k, b) == k + 1)]
fn count_below_ge_total_off_by_one(s: Ghost<IndexVec<u32, u32>>, k: usize, b: usize) { //~ ERROR: Unsat
    if k > 0 {
        count_below_ge_total_off_by_one(s, k - 1, b);
    }
}

// `permutation_split_le` one too strong, false at `b == n`.
#[lemma]
#[requires(b <= n && distinct::<IndexVec<u32, u32>>(s, n))]
#[requires(forall(|p: USize, i: USize|
    0 <= p && p < n && <u32 as Idx>::index_is(s[p], i) ==> i < n))]
#[ensures(cnt_ge::<IndexVec<u32, u32>>(s, n, b) + 1 <= n - b)]
fn split_le_off_by_one(s: Ghost<IndexVec<u32, u32>>, n: usize, b: usize) { //~ ERROR: Unsat
    lemmas::below_at_least(s, n, b);
    lemmas::count_below_ge_total(s, n, b);
}

// `every_index_occurs` reaching one index further, false at `m == n`, as every index is below `n`.
#[lemma]
#[thrust_macros::variant(m)]
#[requires(
    m <= n
    && distinct::<IndexVec<u32, u32>>(s, n)
    && forall(|j: Int| 0 <= j && j < n ==> <u32 as Idx>::index_logic(s[j]) < n)
)]
#[ensures(forall(|i: Int|
    0 <= i && i <= m ==> exists(|j: Int| 0 <= j && j < n && <u32 as Idx>::index_logic(s[j]) == i)))]
fn occurs_one_more(s: Ghost<IndexVec<u32, u32>>, n: usize, m: usize) { //~ ERROR: Unsat
    if m > 0 {
        occurs_one_more(s, n, m - 1);
        lemmas::index_occurs(s, n, m - 1);
    }
}
