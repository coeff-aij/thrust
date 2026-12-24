//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off --cfg thrust_std_conformance
//@rustc-env: THRUST_NO_INJECT_STD=1 THRUST_TRY_SPECS=1 THRUST_VERIFY_ONLY=std_transcriptions::** THRUST_SOLVER=tests/thrust-pcsat-wrapper
// std.rs specializes its spec impls, so a crate compiling it as a source file enables
// `specialization` itself.
#![feature(specialization)]
#![feature(try_blocks)]
#![allow(incomplete_features)]

// Fail twin of `pass/std_specs/option.rs`: `ControlFlow`'s `eq` answers the negation of the
// payloads' `==` for two `Break`s, which its spec does not allow.
#![allow(thrust::negated_implication, thrust::repeated_formula, reason = "std.rs is included as written; where the driver injects it, the lints skip it")]

include!("../../../../std.rs");
include!("../../../../std_try.rs");

#[path = "../../pass/std_specs/auxiliary/std_transcriptions.rs"]
mod std_bodies;

mod std_transcriptions {
    pub use crate::std_bodies::*;
    use crate::thrust_models;
    use std::ops::ControlFlow;
    use thrust_models::{Model, ModelEq};

    pub fn control_flow_eq<B, C>(x: &ControlFlow<B, C>, y: &ControlFlow<B, C>) -> bool
    where
        B: Model + ModelEq + PartialEq,
        C: Model + ModelEq + PartialEq,
    {
        match (x, y) {
            (ControlFlow::Continue(l), ControlFlow::Continue(r)) => *l == *r,
            (ControlFlow::Break(l), ControlFlow::Break(r)) => !(*l == *r),
            _ => false,
        }
    }
}

fn main() {}
