//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60
use thrust_macros::{ensures, requires};
use thrust_models::{forall, Model, model::Int};
// As the fail twin, with the items bounded.
#[thrust::trusted]
#[thrust::callable]
fn consume<I: IteratorSpec<Item = usize>>(it: I) -> usize
where
    I::Item: Model,
{
    it.sum()
}

#[requires(forall(|i: Int| 0 <= i && i < (*v).len() ==> (*v)[i] < 10))]
#[ensures(true)]
fn count_small(v: &[u64]) -> usize {
    consume(v.iter().map(|w| { assert!(*w < 10); 1usize }))
}

fn main() {}

