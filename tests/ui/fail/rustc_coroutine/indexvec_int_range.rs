//@compile-flags: -Adead_code -C debug-assertions=off
//@no-rustfix
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=300
//@rustc-env: THRUST_VERIFY_ONLY=rustc_index::vec,rustc_index::slice::IndexSlice::from_raw,rustc_index::slice::IndexSlice::from_raw_mut,rustc_index::slice::IndexSlice::len,rustc_index::slice::IndexSlice::next_index,rustc_index::slice::IndexSlice::iter,rustc_index::slice::IndexSlice::iter_enumerated,rustc_index::slice::IndexSlice::indices,rustc_index::slice::IndexSlice::iter_mut,rustc_index::slice::IndexSlice::index,rustc_index::slice::IndexSlice::index_mut,rustc_index::slice::IterEnumerated::next,rustc_index::slice::IterEnumerated::produces_refl,rustc_index::slice::IterEnumerated::produces_trans,filled,IndexVec::at
//@rustc-env: THRUST_CHECK_OVERFLOW=conversions
//@rustc-env: THRUST_SPLIT=1
// rustc_index's `IndexVec` and `IndexSlice` under `THRUST_CHECK_OVERFLOW=conversions`, where the model
// of each integer type carries its width: the module tree type-checks with the option, which
// bounds unsigned values above. A check of the option, not a run of the case study: `index.rs`
// verifies these modules; with the option `sum` has no specification, which `count_ones` of
// bit_set.rs and `IndexSlice::invert_bijective_mapping` call, so the stage is selected without
// them.
// `filled` is the caller the trusted `IndexVec` contracts are checked against (rewrites.md S5);
// `IndexVec::at`, the helper the drivers read elements through, is selected so its body is checked
// against its contract.
// The code is the module tree under tests/rustc_coroutine/; this file selects the stage and
// drives it.
#![feature(new_range_api)]

use thrust_macros::{context, ensures, requires};
use thrust_models::FnParam;
#[path = "../../../rustc_coroutine/compiler/rustc_hashes/src/lib.rs"]
pub mod rustc_hashes;
#[path = "../../../rustc_coroutine/compiler/rustc_index/src/lib.rs"]
pub mod rustc_index;
#[path = "../../../rustc_coroutine/compiler/rustc_abi/src/lib.rs"]
pub mod rustc_abi;
#[path = "../../../rustc_coroutine/thrust/mod.rs"]
pub mod case_study;

use thrust_models::forall;

use case_study::USize;
use rustc_index::{Idx, IndexVec};

impl<I: Idx, T> IndexVec<I, T> {
    // rustc reaches the elements through `Index<R: IntoSliceIdx<I, [T]>>` on
    // `IndexSlice`; that path is the part of stage 2 that waits on generic
    // slices, so the element read is spelled out on `IndexVec` here.
    #[inline]
    #[requires(forall(|i: USize| <I as Idx>::index_is(index, i) ==> (0 <= i && i < (*self).len())))]
    #[ensures(forall(|i: USize| <I as Idx>::index_is(index, i) ==> *result == (*self)[i]))]
    fn at(&self, index: I) -> &T {
        &self.raw[index.index()]
    }
}

// //== stage 2 property
//
// Filling a fresh `IndexVec` one `push` at a time leaves exactly one entry per
// step and every entry is the element that was pushed -- what
// `coroutine_saved_local_eligibility` needs of its `assignments` vector, and
// what its `IndexVec::from_elem_n(Unassigned, nb_locals)` stands for.

#[requires(n >= 0)]
#[ensures(result.len() == n)]
#[ensures(forall(|k: USize| 0 <= k && k < n ==> result[k] == elem))]
#[context]
fn filled(n: usize, elem: i64) -> IndexVec<usize, i64> { //~ ERROR: Unsat
    let mut v: IndexVec<usize, i64> = IndexVec::new();
    let mut i = 0;
    while i < n {
        thrust_macros::invariant!(|
            v: IndexVec<usize, i64>,
            i: usize,
            n: FnParam<usize>,
            elem: FnParam<i64>
        |
            v.len() == i
            && i <= n.at_entry()
            && forall(|k: USize| 0 <= k && k < i ==> v[k] == elem.at_entry()));
        // Every entry is one more than the element asked for, so `filled` no
        // longer returns `n` copies of `elem`.
        v.push(elem + 1);
        i += 1;
    }
    v
}

fn main() {
    let mut v: IndexVec<usize, i64> = IndexVec::new();
    let a = v.push(10);
    let b = v.push(20);
    assert!(v.len() == 2);
    assert!(*v.at(a) == 10);
    assert!(*v.at(b) == 20);

    let w = filled(3, 7);
    assert!(w.len() == 3);
    assert!(*w.at(2) == 7);
}
