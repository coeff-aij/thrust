// The names of the macros whose formulas `context` rewrites against the host's generics. This file
// is a module of thrust-macros and is included by the driver's loader (`src/context_inject.rs`),
// so that the loader and `context` agree on them: `context_carrying_form` in `context.rs` has a
// test that it accepts exactly these names.

/// Found by their last path segment, as `use thrust_macros::invariant;` writes them bare.
pub(crate) const FORMULA_MACROS: &[&str] = &[
    "invariant",
    "partial_invariant",
    "proof_assert",
    "assume",
    "ghost",
    "choose",
    "closure",
];
