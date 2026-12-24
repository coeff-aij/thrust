//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_CHECK_OVERFLOW=conversions THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A signed field of a quantified struct gets no lower bound: `-1` is a value of `i64`.
use thrust_macros::ensures;
use thrust_models::forall;

#[derive(Clone, Copy)]
struct Size {
    raw: u64,
    delta: i64,
}

#[ensures(forall(|x: Size| x.raw >= 0 && x.delta >= 0))]
fn weights() {}

fn main() {}
