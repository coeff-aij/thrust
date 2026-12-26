//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The function is checked for every `N`, where the vector is not known to have the length `N` that the
// model states: nothing keeps it.
use thrust_macros::{ensures, requires};
use thrust_models::Model;

struct Fixed<const N: usize>(Vec<i64>);

impl<const N: usize> Model for Fixed<N> {
    type Ty = ([i64; N],);
}

#[requires((*fixed).0.len() == 2)]
#[ensures(true)]
fn needs_two(fixed: &Fixed<2>) {}

#[requires(true)]
#[ensures(true)]
fn clear<const N: usize>(fixed: &mut Fixed<N>) {
    fixed.0.clear(); //~ ERROR: does not have every value of `std::vec::Vec<i64>`
}

#[thrust::callable]
fn wrong(mut fixed: Fixed<2>) {
    clear(&mut fixed);
    needs_two(&fixed);
}

fn main() {}
