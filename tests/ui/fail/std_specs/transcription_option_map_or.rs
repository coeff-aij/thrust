//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off --cfg thrust_std_conformance
//@rustc-env: THRUST_NO_INJECT_STD=1 THRUST_TRY_SPECS=1 THRUST_VERIFY_ONLY=std_transcriptions::option_map_or THRUST_SOLVER=tests/thrust-pcsat-wrapper
// std.rs specializes its spec impls, so a crate compiling it as a source file enables
// `specialization` itself.
#![feature(specialization)]
#![feature(try_blocks)]
#![allow(incomplete_features)]

// Fail twin of `pass/std_specs/option.rs`: `map_or` answers the default for a `Some`, which its
// spec does not allow.
#![allow(thrust::negated_implication, thrust::repeated_formula, reason = "std.rs is included as written; where the driver injects it, the lints skip it")]

include!("../../../../std.rs");
include!("../../../../std_try.rs");

#[path = "../../pass/std_specs/auxiliary/std_transcriptions.rs"]
mod std_bodies;

mod std_transcriptions {
    pub use crate::std_bodies::*;
    use crate::thrust_models;
    use thrust_models::Model;

    pub fn option_map_or<T, U, F>(opt: Option<T>, default: U, f: F) -> U
    where
        T: Model,
        U: Model,
        F: FnOnce(T) -> U,
    {
        match opt {
            Some(_) => default,
            None => default,
        }
    }
}

fn main() {}
