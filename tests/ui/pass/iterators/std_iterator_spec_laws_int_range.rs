//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_CHECK_OVERFLOW=conversions THRUST_NO_INJECT_STD=1 THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=120
//@rustc-env: THRUST_SPLIT=4 THRUST_SPLIT_GOALS=1
// std.rs specializes its spec impls, so a crate compiling it as a source file enables
// `specialization` itself.
#![feature(specialization)]
#![allow(incomplete_features)]

// `std_iterator_spec_laws.rs` under `THRUST_CHECK_OVERFLOW`, where the models of `Range` and
// `Enumerate` count in `UIntN`/`IntN`.
// The bodies of the injected std.rs are not analyzed in the crates it is injected into. Compiled
// here as an ordinary source file, its bodies are checked: each `IteratorSpec` impl proves
// `produces_refl` and `produces_trans` with an empty body.
// On fptprove 2493045c3 the `produces_trans` of `Enumerate` and `Zip` time out: their `produces`
// states the inner iterators' history under an existential, whose witness that build does not find.
#![allow(thrust::negated_implication, thrust::repeated_formula, reason = "std.rs is included as written; where the driver injects it, the lints skip it")]

include!("../../../../std.rs");

fn main() {}
