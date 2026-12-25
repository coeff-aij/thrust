//@no-rustfix
//@compile-flags: -C debug-assertions=off
// The bounds of `X` admit no impl of the trait in the crate, so there is none to read: the function
// may read the final value of a `&mut` that `X` holds.
use thrust_macros::{context, ensures, ghost, logic, requires};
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

trait Marked {}

#[context]
#[requires(true)]
#[ensures(result == X::rank(*x) + 1)]
fn next_rank<X: Rank + Marked>(x: &X) -> Ghost<Int> {
    ghost!(|x: &X| -> Int { X::rank(*x) + 1 }) //~ ERROR: this `ghost!` reads the final value of a `&mut`
}

fn main() {}
