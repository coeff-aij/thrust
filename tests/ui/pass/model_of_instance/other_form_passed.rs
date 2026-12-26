//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// No contract of the functions that take the ring speaks of it, so its form does not matter to them.

use thrust_models::Model;

struct Ring<X>(X, usize);

impl Model for Ring<i64> {
    type Ty = <Vec<i64> as Model>::Ty;
}

trait Log: Copy {
    #[thrust::callable]
    fn log(ring: &Ring<Self>);
}

impl Log for i64 {
    #[thrust::callable]
    fn log(_: &Ring<i64>) {}
}

#[thrust::callable]
fn check<X: Copy>(_: &Ring<X>) {}

#[thrust::callable]
fn make<X: Copy + Log>(x: X) -> Ring<X> {
    let ring = Ring(x, 0);
    check(&ring);
    X::log(&ring);
    ring
}

fn main() {
    let ring = make(3i64);
    check(&ring);
}
