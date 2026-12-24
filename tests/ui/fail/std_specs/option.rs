//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off --cfg thrust_std_conformance
//@rustc-env: THRUST_NO_INJECT_STD=1 THRUST_TRY_SPECS=1 THRUST_VERIFY_ONLY=std_transcriptions::** THRUST_SOLVER=tests/thrust-pcsat-wrapper
// std.rs specializes its spec impls, so a crate compiling it as a source file enables
// `specialization` itself.
#![feature(specialization)]
#![feature(try_blocks)]
#![allow(incomplete_features)]

// Fail twin of `pass/std_specs/option.rs`: `branch` breaks for `Some`, which its spec does not
// allow.
#![allow(thrust::negated_implication, thrust::repeated_formula, reason = "std.rs is included as written; where the driver injects it, the lints skip it")]

include!("../../../../std.rs");
include!("../../../../std_try.rs");

#[path = "../../pass/std_specs/auxiliary/std_transcriptions.rs"]
mod std_bodies;

mod std_transcriptions {
    pub use crate::std_bodies::*;
    use std::convert::Infallible;
    use std::ops::ControlFlow;

    pub fn option_branch<T>(opt: Option<T>) -> ControlFlow<Option<Infallible>, T> {
        match opt {
            Some(_) => ControlFlow::Break(None),
            None => ControlFlow::Break(None),
        }
    }
}

fn main() {}
