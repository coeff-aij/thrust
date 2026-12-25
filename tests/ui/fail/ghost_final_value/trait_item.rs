//@no-rustfix
//@compile-flags: -C debug-assertions=off
// As in the pass test, but one impl reads the final value of its `&mut`: stored through that
// borrow, `next_rank` would be one more than itself.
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

impl Rank for &mut Ghost<Int> {
    #[logic]
    fn rank(self) -> Int {
        !self
    }
}

#[context]
#[requires(true)]
#[ensures(result == X::rank(*x) + 1)]
fn next_rank<X: Rank>(x: &X) -> Ghost<Int> {
    ghost!(|x: &X| -> Int { X::rank(*x) + 1 }) //~ ERROR: this `ghost!` reads the final value of a `&mut`
}

fn main() {
    let mut g: Ghost<Int> = ghost!(0);
    let r = &mut g;
    *r = next_rank(&r);
    assert!(false);
}
