//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The model of the instance is that of its one field, which code there reads through it.

use thrust_models::Model;

struct Id<X>(X);

impl Model for Id<u64> {
    type Ty = <u64 as Model>::Ty;
}

impl Model for Id<(u64, bool)> {
    type Ty = (<u64 as Model>::Ty, <bool as Model>::Ty);
}

#[thrust::callable]
fn make<X>(x: X) -> Id<X> {
    Id(x)
}

fn main() {
    let id = make(1u64);
    assert!(id.0 >= 0);
    let id = make((1u64, true));
    assert!(id.0 .0 >= 0);
}
