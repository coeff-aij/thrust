//@check-pass
//@edition: 2024
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=300 THRUST_TRY_SPECS=1
//@rustc-env: THRUST_VERIFY_ONLY=crate
//@rustc-env: THRUST_SPLIT=1 THRUST_SPLIT_GOALS=1
// The caller of `LayoutCalculator::univariant` (`drive`, this file's own code, `crate`), which
// establishes its precondition; `univariant` is taken on its contract here (its body is the
// generated root univariant.rs's).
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

use rustc_abi::{HasDataLayout, LayoutCalculator, LayoutData, ReprOptions, StructKind};
use rustc_index::{Idx, IndexSlice};

// A caller of `univariant` that establishes its precondition, the size bound included.
#[thrust_macros::context]
#[thrust_macros::requires(
    LayoutCalculator::<Cx>::layout_pre::<FieldIdx, VariantIdx, F>(*calc, fields, kind)
    && LayoutCalculator::<Cx>::fits_in_any_order::<FieldIdx, VariantIdx, F>(
        *calc,
        fields,
        repr,
        kind
    )
    && LayoutCalculator::<Cx>::deref_functional::<FieldIdx, VariantIdx, F>()
    && LayoutCalculator::<Cx>::prefix_fits(repr, kind)
)]
#[thrust_macros::ensures(true)]
fn drive<
    'a,
    Cx: HasDataLayout + thrust_models::Model<Ty: PartialEq>,
    FieldIdx: Idx + thrust_models::Model<Ty: PartialEq>,
    VariantIdx: Idx + thrust_models::Model<Ty: PartialEq>,
    F: core::ops::Deref<Target = &'a LayoutData<FieldIdx, VariantIdx>> + core::fmt::Debug + Copy + rustc_abi::Weighted<Ty: PartialEq>,
>(
    calc: &LayoutCalculator<Cx>,
    fields: &IndexSlice<FieldIdx, F>,
    repr: &ReprOptions,
    kind: StructKind,
) {
    let _ = calc.univariant(fields, repr, kind);
}

fn main() {}
