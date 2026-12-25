//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// The trait's item is called at an associated type of the type parameter, here an iterator's item:
// it stands for that of each impl, and none in the crate reads a final value.
use thrust_macros::{context, ensures, ghost, logic, proof_assert, requires};
use thrust_models::model::Int;
use thrust_models::{Ghost, Model};

trait Rank: Model {
    #[logic]
    fn rank(self) -> Int;
}

impl Rank for &mut Ghost<Int> {
    #[logic]
    fn rank(self) -> Int {
        *self
    }
}

#[context]
#[requires(true)]
#[ensures(result == <I::Item as Rank>::rank(*x) + 1)]
fn next_rank<I: Iterator>(iter: &I, x: &I::Item) -> Ghost<Int>
where
    I::Item: Rank,
{
    ghost!(|x: &I::Item| -> Int { <I::Item as Rank>::rank(*x) + 1 })
}

fn main() {
    let mut g: Ghost<Int> = ghost!(0);
    let r = &mut g;
    let iter: std::option::IntoIter<&mut Ghost<Int>> = None.into_iter();
    *r = next_rank(&iter, &r);
    proof_assert!(|g: Ghost<Int>| g == 1);
}
