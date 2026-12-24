//@check-pass
//@compile-flags: -C debug-assertions=off --cfg thrust_std_conformance
//@rustc-env: THRUST_NO_INJECT_STD=1 THRUST_TRY_SPECS=1 THRUST_VERIFY_ONLY=std_transcriptions::** THRUST_SOLVER=tests/thrust-pcsat-wrapper
// std.rs specializes its spec impls, so a crate compiling it as a source file enables
// `specialization` itself.
#![feature(specialization)]
#![feature(try_blocks)]
#![allow(incomplete_features)]

// The specs of `Option`'s methods in `std.rs` and `std_try.rs` whose std bodies are safe code, and
// of `Iterator`'s `all` and `any`, checked against std bodies: under `cfg(thrust_std_conformance)`
// each spec's target is the transcription in auxiliary/std_transcriptions.rs, a local function
// whose body Thrust checks against the spec. For `all` and `any` that body is `slice::Iter`'s
// override, a loop over `next`, checked at every `I: IteratorSpec` relative to `next`'s contract;
// core's default goes through `try_fold`, and an iterator's own `try_fold` is assumed to step it as
// `next` does (README, the `for`-loop paragraph). The query has forall sorts (the transcriptions
// are generic), so it needs PCSat; z3 does not read it.
#![allow(thrust::negated_implication, thrust::repeated_formula, reason = "std.rs is included as written; where the driver injects it, the lints skip it")]

include!("../../../../std.rs");
include!("../../../../std_try.rs");

#[path = "auxiliary/std_transcriptions.rs"]
mod std_transcriptions;

fn main() {}
