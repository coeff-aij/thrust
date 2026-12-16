//@check-pass
//@compile-flags: -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_CHECK_OVERFLOW=conversions THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_macros::ghost;
use thrust_models::Model;
// The twin of the fail file: the ghost term's payload is in range, so its obligation holds.
use thrust_models::model::UIntN;
use thrust_models::Ghost;

pub enum E {
    A(UIntN<64>),
    B,
}

impl Model for E {
    type Ty = Self;
}

fn take(g: Ghost<E>) {
    let _ = g;
}

#[thrust::callable]
fn f(x: usize) {
    if x == 0 {
        let g = ghost!(|x: usize| -> E { E::A(x) });
        take(g);
        assert!(x == 0);
    }
}

fn main() {}
