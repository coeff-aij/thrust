//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The contract allows a vector longer than the length that the model states.
use thrust_macros::{ensures, requires};
use thrust_models::Model;

struct Fixed<const N: usize>(Vec<i64>);

impl<const N: usize> Model for Fixed<N> {
    type Ty = ([i64; N],);
}

#[requires((*fixed).0.len() == 2)]
#[ensures(true)]
fn needs_two(fixed: &Fixed<2>) {}

#[requires(v.len() >= N)]
#[ensures(true)]
fn fixed<const N: usize>(v: Vec<i64>) -> Fixed<N> {
    Fixed(v)
}

fn main() {
    let mut v = Vec::new();
    v.push(1);
    v.push(2);
    needs_two(&fixed(v));
}
