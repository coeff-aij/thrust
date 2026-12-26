//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// A clone has the length that the model states, as the value it is a clone of has.
use thrust_macros::{ensures, requires};
use thrust_models::Model;

#[derive(Clone)]
struct Fixed<const N: usize>(Vec<i64>);

impl<const N: usize> Model for Fixed<N> {
    type Ty = ([i64; N],);
}

#[requires((*fixed).0.len() == 2)]
#[ensures(true)]
fn needs_two(fixed: &Fixed<2>) {}

#[requires(true)]
#[ensures(true)]
fn copy<const N: usize>(fixed: &Fixed<N>) -> Fixed<N> {
    fixed.clone()
}

fn main() {
    let mut v = Vec::new();
    v.push(1);
    v.push(2);
    needs_two(&copy(&Fixed(v)));
}
