//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_NO_INJECT_STD=1 THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=120
//@rustc-env: THRUST_SPLIT=4 THRUST_SPLIT_GOALS=1
// std.rs specializes its spec impls, so a crate compiling it as a source file enables
// `specialization` itself.
#![feature(specialization)]
#![allow(incomplete_features)]

// The bodies of the injected std.rs are not analyzed in the crates it is injected into. Compiled
// here as an ordinary source file, its bodies are checked: each `IteratorSpec` impl proves
// `produces_refl` and `produces_trans`, and each `DoubleEndedIteratorSpec` impl `produces_back_refl`
// and `produces_back_trans`, with an empty body, except the `produces_trans` of `Filter` and
// `Chain`, which call the lemmas of their witnesses and their cases.
#![allow(thrust::negated_implication, thrust::repeated_formula, reason = "std.rs is included as written; where the driver injects it, the lints skip it")]

include!("../../../../std.rs");

fn main() {}
