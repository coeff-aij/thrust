//@no-rustfix
//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=120
//@rustc-env: THRUST_VERIFY_ONLY=IndexVec::at
//@rustc-env: THRUST_INT_RANGE=conversions
#![feature(new_range_api)]

#[path = "../../../../rustc_coroutine/compiler/rustc_hashes/src/lib.rs"]
pub mod rustc_hashes;
#[path = "../../../../rustc_coroutine/compiler/rustc_index/src/lib.rs"]
pub mod rustc_index;
#[path = "../../../../rustc_coroutine/compiler/rustc_abi/src/lib.rs"]
pub mod rustc_abi;
#[path = "../../../../rustc_coroutine/thrust/mod.rs"]
pub mod case_study;

// `IndexVec::at` of indexvec_int_range.rs with a wrong contract: the result is not the element.
// Only `at` is selected, so the refutation comes from its body, in a few seconds.
use thrust_models::forall;

use case_study::USize;
use rustc_index::{Idx, IndexVec};

#[thrust_macros::context]
impl<I: Idx, T> IndexVec<I, T> {
    // rustc reaches the elements through `Index<R: IntoSliceIdx<I, [T]>>` on
    // `IndexSlice`; that path is the part of stage 2 that waits on generic
    // slices, so the element read is spelled out on `IndexVec` here.
    #[inline]
    #[thrust_macros::requires(forall(|i: USize| <I as Idx>::index_is(index, i) ==> (0 <= i && i < (*self).len())))]
    #[thrust_macros::ensures(forall(|i: USize| <I as Idx>::index_is(index, i) ==> *result != (*self)[i]))]
    fn at(&self, index: I) -> &T {
        &self.raw[index.index()]
    }
}

fn main() {}
