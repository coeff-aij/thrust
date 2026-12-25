//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// The trait has no impl in the crate, so the crate calls the function at no type; its impls are in
// the crates that use this one.
use thrust_macros::{context, ensures, ghost, logic, requires};
use thrust_models::model::Int;
use thrust_models::{Ghost, Model};

pub trait Rank: Model {
    #[logic]
    fn rank(self) -> Int;
}

#[context]
#[requires(true)]
#[ensures(result == X::rank(*x) + 1)]
pub fn next_rank<X: Rank>(x: &X) -> Ghost<Int> {
    ghost!(|x: &X| -> Int { X::rank(*x) + 1 })
}

fn main() {}
