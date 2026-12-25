//@no-rustfix
//@compile-flags: -C debug-assertions=off
// The crate has no impl of the trait to read: the function may read the final value of a `&mut`
// that `X` holds.
use thrust_macros::{context, ensures, ghost, logic, requires};
use thrust_models::model::Int;
use thrust_models::{Ghost, Model};

trait Rank: Model {
    #[logic]
    fn rank(self) -> Int;
}

#[context]
#[requires(true)]
#[ensures(result == X::rank(*x) + 1)]
fn next_rank<X: Rank>(x: &X) -> Ghost<Int> {
    ghost!(|x: &X| -> Int { X::rank(*x) + 1 }) //~ ERROR: this `ghost!` reads the final value of a `&mut`
}

fn main() {}
