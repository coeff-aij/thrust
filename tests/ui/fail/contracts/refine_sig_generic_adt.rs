//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
//@error-in-other-file: Unsat
use thrust_macros::sig;
use thrust_models::Model;
pub enum Pair<T> {
    Mk(T, T),
}

impl<T> Model for Pair<T> {
    type Ty = Self;
}

#[sig(fn(p: Pair<{ v: i32 | v > 0 }>) -> { r: i32 | r > 100 })]
fn second(p: Pair<i32>) -> i32 {
    match p {
        Pair::Mk(_, b) => b,
    }
}

fn main() {}
