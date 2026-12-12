//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=300 THRUST_TRY_SPECS=1
//@rustc-env: THRUST_VERIFY_ONLY=crate,rustc_index::vec::IndexVec,rustc_index::slice::IndexSlice::index,rustc_index::slice::IndexSlice::len,rustc_index::slice::IndexSlice::next_index,rustc_index::bit_set::DenseBitSet::insert,rustc_index::bit_set::DenseBitSet::new_empty,rustc_index::bit_set::BitIter::next,rustc_index::bit_set::BitMatrix::iter,rustc_index::bit_set::BitMatrix::range,rustc_index::bit_set::row_cols_below,rustc_index::idx::IdxRange::next,rustc_index::bit_set::DenseBitSet::contains,rustc_index::bit_set::DenseBitSet::iter
//@rustc-env: THRUST_SPLIT=1 THRUST_SPLIT_GOALS=1
// The test code of this file (`crate`): `filled`, `two_members` and `column_bound`, the callers
// the contracts of rustc_index (`Idx`, `IndexVec` and `IndexSlice`, the bit sets, and the own
// iterators of rewrites.md R2 to R4) are checked against (rewrites.md S5); rustc_index's bodies
// are the generated rustc_index_*_helpers.rs roots', but for `IndexVec` and `IndexSlice::index`,
// which are analyzed here too (the drivers hand `deref` a function pointer and read through
// `read_entry`, which Thrust follows only into analyzed code), and for the slice, bit-set and
// range functions the drivers run at their instances, which Thrust checks there only when they
// are selected.
// The code is the module tree under tests/rustc_coroutine/; this file drives it.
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

use thrust_models::forall;

use case_study::USize;
use rustc_index::bit_set::{BitMatrix, DenseBitSet, WordIter};
use rustc_index::{Idx, IdxRange, IndexSlice, IndexVec};

#[thrust_macros::context]
impl<I: Idx, T> IndexVec<I, T> {
    // rustc reaches the elements through `Index<R: IntoSliceIdx<I, [T]>>` on
    // `IndexSlice`; that path is the part of stage 2 that waits on generic
    // slices, so the element read is spelled out on `IndexVec` here.
    #[inline]
    #[thrust_macros::requires(forall(|i: USize| <I as Idx>::index_is(index, i) ==> (0 <= i && i < (*self).len())))]
    #[thrust_macros::ensures(forall(|i: USize| <I as Idx>::index_is(index, i) ==> *result == (*self)[i]))]
    fn at(&self, index: I) -> &T {
        &self.raw[index.index()]
    }
}

// A read through `Index` on `IndexSlice`, as rustc's code reads `variant_fields[v]`: the call
// that checks `IndexSlice::index`'s body against its extern specification.
#[thrust_macros::context]
#[thrust_macros::requires(<I as Idx>::index_logic(index) < (*slice).len())]
#[thrust_macros::ensures(*result == (*slice)[<I as Idx>::index_logic(index)])]
fn read_entry<I: Idx + thrust_models::Model, T: thrust_models::Model>(slice: &IndexSlice<I, T>, index: I) -> &T {
    &slice[index]
}

// //== stage 2 property
//
// Filling a fresh `IndexVec` one `push` at a time leaves exactly one entry per
// step and every entry is the element that was pushed -- what
// `coroutine_saved_local_eligibility` needs of its `assignments` vector, and
// what its `IndexVec::from_elem_n(Unassigned, nb_locals)` stands for.

#[thrust_macros::requires(n >= 0)]
#[thrust_macros::ensures(result.len() == n)]
#[thrust_macros::ensures(forall(|k: USize| 0 <= k && k < n ==> result[k] == elem))]
#[thrust_macros::context]
fn filled(n: usize, elem: i64) -> IndexVec<usize, i64> {
    let mut v: IndexVec<usize, i64> = IndexVec::new();
    let mut i = 0;
    while i < n {
        thrust_macros::invariant!(
            |v: IndexVec<usize, i64>,
             i: usize,
             n: thrust_models::FnParam<usize>,
             elem: thrust_models::FnParam<i64>|
                v.len() == i
                    && i <= n.at_entry()
                    && forall(|k: USize| 0 <= k && k < i ==> v[k] == elem.at_entry())
        );
        v.push(elem);
        i += 1;
    }
    v
}

// The count of members, through `insert`'s contract: inserting 1 twice counts once.
#[thrust_macros::ensures(DenseBitSet::<usize>::card(result) == 2)]
fn two_members() -> DenseBitSet<usize> {
    let mut set: DenseBitSet<usize> = DenseBitSet::new_empty(5);
    set.insert(1);
    set.insert(1);
    set.insert(2);
    set
}

// Every column a row of a matrix yields is below its column bound, given that no bit is set at
// or past it.
#[thrust_macros::requires(BitMatrix::<usize, usize>::wf(*m) && 0 < (*m).num_rows && *(*m).col_bound == 5
    && BitMatrix::<usize, usize>::cols_below(*m, *(*m).col_bound))]
#[thrust_macros::ensures(true)]
fn column_bound(m: &BitMatrix<usize, usize>) {
    let mut it = m.iter(0);
    match it.next() {
        Some(e) => assert!(e < 5),
        None => {}
    }
}

fn main() {
    drive_iterators();
    drive_index_vec();
    drive_bit_sets();
}

fn drive_iterators() {
    let mut range: IdxRange<usize> = IdxRange::new(0, 3);
    // Verified through `IdxRange::new`'s inferred postcondition.
    assert!(range.start == 0 && range.end == 3);
    // Verified via the `next` contract above: `Idx for usize` reads
    // `index_is(self, i)` as `self == i`, so the k-th call yields `Some(k)`.
    let a = range.next();
    assert!(a.unwrap() == 0);
    assert!(range.start == 1);
    let b = range.next();
    assert!(b.unwrap() == 1);
    let c = range.next();
    assert!(c.unwrap() == 2);
    assert!(range.start == 3);
    let d = range.next();
    assert!(d.is_none());

    let mut wi: WordIter<'static> = WordIter::new(words());
    // Verified through `WordIter::new`'s postcondition.
    assert!(wi.pos == 0);
    // Verified via the `next` contract above.
    let w0 = wi.next();
    assert!(*w0.unwrap() == 10);
    assert!(wi.pos == 1);
    let w1 = wi.next();
    assert!(*w1.unwrap() == 20);
    assert!(wi.pos == 2);
}

#[thrust_macros::requires(true)]
#[thrust_macros::ensures(
    (*result).len() == 3
        && (*result)[0] == 10
        && (*result)[1] == 20
        && (*result)[2] == 30
)]
fn words() -> &'static [u64] {
    &[10, 20, 30]
}

fn drive_index_vec() {
    let mut v: IndexVec<usize, i64> = IndexVec::new();
    let a = v.push(10);
    let b = v.push(20);
    assert!(v.len() == 2);
    assert!(*v.at(a) == 10);
    assert!(*v.at(b) == 20);
    assert!(*read_entry(&v, b) == 20);

    let w = filled(3, 7);
    assert!(w.len() == 3);
    assert!(*w.at(2) == 7);
}

fn drive_bit_sets() {
    let mut set: DenseBitSet<usize> = DenseBitSet::new_empty(5);
    set.insert(3);
    assert!(set.contains(3));
    assert!(!set.contains(2));

    // `iter`'s ensures make the iterator's elements the set's members, so the only element is 3;
    // `IteratorSpec` carries the domain bound to the second call.
    let mut it = set.iter();
    match it.next() {
        Some(e) => assert!(e == 3),
        None => {}
    }
    match it.next() {
        Some(e) => assert!(e < 5),
        None => {}
    }
}
