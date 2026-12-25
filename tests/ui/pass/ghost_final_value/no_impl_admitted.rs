//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// The bounds of `X` admit the impl for `i64`, and it reads no final value.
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

impl Marked for i64 {}

#[context]
#[requires(true)]
#[ensures(result == X::rank(*x) + 1)]
fn next_rank<X: Rank + Marked>(x: &X) -> Ghost<Int> {
    ghost!(|x: &X| -> Int { X::rank(*x) + 1 })
}

fn main() {}
