//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// At a type parameter a trait's logic function stands for that of every impl in the crate. None
// here reads a final value, so a ghost term may call it.
use thrust_macros::{context, ensures, ghost, logic, proof_assert, requires};
use thrust_models::model::Int;
use thrust_models::{Ghost, Model};

trait Rank: Model {
    #[logic]
    fn rank(self) -> Int;
}

impl Rank for i64 {
    #[logic]
    fn rank(self) -> Int {
        self
    }
}

impl Rank for &mut Ghost<Int> {
    #[logic]
    fn rank(self) -> Int {
        *self
    }
}

#[context]
#[requires(true)]
#[ensures(result == X::rank(*x) + 1)]
fn next_rank<X: Rank>(x: &X) -> Ghost<Int> {
    ghost!(|x: &X| -> Int { X::rank(*x) + 1 })
}

fn main() {
    let mut g: Ghost<Int> = ghost!(0);
    let r = &mut g;
    *r = next_rank(&r);
    proof_assert!(|g: Ghost<Int>| g == 1);
}
