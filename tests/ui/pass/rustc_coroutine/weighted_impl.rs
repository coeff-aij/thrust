//@ignore-on-host
//@edition: 2024
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=300 THRUST_TRY_SPECS=1
//@rustc-env: THRUST_VERIFY_ONLY=layout_is_deref_functional,layout_weight_nonneg,Layout::deref
//@rustc-env: THRUST_SPLIT=1 THRUST_SPLIT_GOALS=1
// The requirement on the field type that `layout()`, `univariant` and `place_field` take
// (`LayoutCalculator::deref_functional`: `deref_unique` and `weight_graph`), discharged at a
// concrete type: rustc's `Layout`, an interned pointer to a `LayoutData`, which dereferences to
// the `&LayoutData` it holds. `Layout`'s `Weighted` instance is the weight of that referent, and
// `layout_is_deref_functional` proves the requirement of it, in the default integer mode that
// the case-study roots run in. `weight_graph`'s `forall x. weight_of(x) >= 0` takes
// `layout_weight_nonneg` at every `x`, whose nested unsigned integers have `>= 0` as facts of
// their type (a quantified variable ranges over the facts of its type in every mode).
// Draft: no root calls `univariant` or `layout()` at this type yet, and `ignore-on-host` keeps it
// out of the ui run.
// The code is the module tree under tests/rustc_coroutine/; this file selects the stage and
// drives it.
#![feature(new_range_api)]

#[path = "../../../rustc_coroutine/compiler/rustc_hashes/src/lib.rs"]
pub mod rustc_hashes;
#[path = "../../../rustc_coroutine/compiler/rustc_index/src/lib.rs"]
pub mod rustc_index;
#[path = "../../../rustc_coroutine/compiler/rustc_abi/src/lib.rs"]
pub mod rustc_abi;
#[path = "../../../rustc_coroutine/thrust/mod.rs"]
pub mod case_study;

use core::ops::Deref;
use rustc_abi::{LayoutCalculator, LayoutData, TargetDataLayout, Weighted};
use thrust_models::forall;
use thrust_models::model::{Int, Seq};

/// rustc's `Interned`: a reference to the one copy of a value.
#[derive(PartialEq, Eq)]
pub struct Interned<'a, T>(&'a T);

impl<'a, T> Clone for Interned<'a, T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<'a, T> Copy for Interned<'a, T> {}

// `univariant` bounds `F: Debug`; `LayoutData` has no `Debug`, so this stand-in prints nothing.
impl<'a, T> core::fmt::Debug for Interned<'a, T> {
    fn fmt(&self, _f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        Ok(())
    }
}

/// rustc's `Layout`: an interned `LayoutData`.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct Layout<'a>(Interned<'a, LayoutData<u32, u32>>);

impl<'a> thrust_models::Model for Layout<'a> {
    type Ty = Self;
}

#[thrust_macros::context]
impl<'a> Deref for Layout<'a> {
    type Target = &'a LayoutData<u32, u32>;

    #[thrust_macros::requires(true)]
    #[thrust_macros::ensures(**result == *(*self).0.0)]
    fn deref(&self) -> &&'a LayoutData<u32, u32> {
        &self.0.0
    }
}

#[thrust_macros::context]
impl<'a> Weighted for Layout<'a> {
    #[thrust_macros::logic]
    fn weight_of(x: Self) -> Int {
        // `pow2` takes a `UInt`, which `0 + q` is for a `u8` exponent `q`; `-(-a - b)` is `a + b`
        // as the `Int` that `weight_of` returns.
        -(-(rustc_abi::pow2(Seq::<Int>::empty().len() + (*x.0.0).align.abi.pow2) * 2)
            - (*x.0.0).size.raw)
    }
}

/// A layout's weight is non-negative, as `weight_graph` states of every value.
#[thrust_macros::context]
#[thrust_macros::lemma]
#[thrust_macros::ensures(<Layout as Weighted>::weight_of(x) >= 0)]
fn layout_weight_nonneg(x: Layout) {
    thrust_macros::use_lemma!(rustc_abi::pow2_pos((*x.0.0).align.abi.pow2 as u64));
}

#[thrust_macros::context]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(LayoutCalculator::<TargetDataLayout>::deref_unique::<u32, u32, Layout>())]
#[thrust_macros::ensures(LayoutCalculator::<TargetDataLayout>::weight_graph::<u32, u32, Layout>())]
#[thrust_macros::ensures(
    LayoutCalculator::<TargetDataLayout>::deref_functional::<u32, u32, Layout>()
)]
#[thrust::reveal(LayoutCalculator::weight_graph)]
fn layout_is_deref_functional() {
    thrust_macros::use_lemma!(forall(|x: Layout| layout_weight_nonneg(x)));
}

fn main() {}
