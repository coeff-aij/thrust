//@error-in-other-file: component 1 of the tuple `()` is read
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The contract of `same` holds of two equal pairs, not of two pairs whose models are equal: all pairs
// have one model at `X = u8`. The body is checked there, and reads a field that the model leaves out.

use thrust_macros::{ensures, requires};
use thrust_models::Model;

struct Pair<X>(X, i64);

impl Model for Pair<u8> {
    type Ty = ();
}

#[thrust::callable]
fn pair<X>(x: X, y: i64) -> Pair<X> {
    Pair(x, y)
}

#[requires(a == b)]
#[ensures(result)]
fn same<X: Model>(a: Pair<X>, b: Pair<X>) -> bool
where
    Pair<X>: Model,
{
    a.1 == b.1
}

fn main() {
    assert!(same(pair(1u8, 1), pair(1u8, 2)));
}
