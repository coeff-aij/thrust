//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
//@error-in-other-file: Unsat
use thrust_macros::{param, ret};
use thrust_models::Model;
pub enum Pair<T> {
    Mk(T, T),
}

impl<T> Model for Pair<T> {
    type Ty = Self;
}

#[param(p: { q: Pair<{ v: i32 | v > 0 }> | true })]
#[ret({ r: i32 | r > 100 })]
fn first(p: Pair<i32>) -> i32 {
    match p {
        Pair::Mk(a, _) => a,
    }
}

fn main() {}
