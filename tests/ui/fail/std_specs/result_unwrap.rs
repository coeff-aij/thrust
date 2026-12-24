//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off --cfg thrust_std_conformance
//@rustc-env: THRUST_NO_INJECT_STD=1 THRUST_TRY_SPECS=1 THRUST_VERIFY_ONLY=std_transcriptions::result_unwrap_transcription::result_unwrap THRUST_SOLVER=tests/thrust-pcsat-wrapper
// std.rs specializes its spec impls, so a crate compiling it as a source file enables
// `specialization` itself.
#![feature(specialization)]
#![feature(try_blocks)]
#![allow(incomplete_features)]

// Fail twin of `pass/std_specs/option.rs`: `unwrap` panics for an `Ok`, which its spec does not
// allow.
#![allow(thrust::negated_implication, thrust::repeated_formula, reason = "std.rs is included as written; where the driver injects it, the lints skip it")]

include!("../../../../std.rs");
include!("../../../../std_try.rs");

#[path = "../../pass/std_specs/auxiliary/std_transcriptions.rs"]
mod std_bodies;

mod std_transcriptions {
    pub use crate::std_bodies::*;
    use crate::thrust_models;

    pub mod result_unwrap_transcription {
        use super::thrust_models;

        fn unwrap_failed<E: std::fmt::Debug>(_msg: &str, _error: &E) -> ! {
            panic!()
        }

        pub fn result_unwrap<T, E>(res: Result<T, E>) -> T
        where
            T: thrust_models::Model,
            E: thrust_models::Model + std::fmt::Debug,
        {
            match res {
                Ok(_) => unwrap_failed("called `Result::unwrap()` on an `Err` value", &0),
                Err(e) => unwrap_failed("called `Result::unwrap()` on an `Err` value", &e),
            }
        }
    }
}

fn main() {}
