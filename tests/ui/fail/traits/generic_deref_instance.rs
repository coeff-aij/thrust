//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_macros::{ensures, requires};
use thrust_models::Model;
use std::ops::Deref;
use thrust_models::forall;

#[derive(Clone, Copy)]
struct Wrapper(u64);

impl Model for Wrapper {
    type Ty = (u64,);
}

impl Deref for Wrapper {
    type Target = u64;

    #[thrust::trusted]
    fn deref(&self) -> &u64 {
        &self.0
    }
}

#[thrust::extern_spec_fn]
#[requires(true)]
#[ensures(*result == (*w).0)]
fn _extern_spec_wrapper_deref(w: &Wrapper) -> &u64 {
    <Wrapper as Deref>::deref(w)
}

#[requires(forall(|r: &u64| thrust_macros::post!(<F as Deref>::deref(&x), r) ==> *r > 0))]
#[ensures(result > 0)]
fn read<F: Deref<Target = u64> + Copy>(x: F) -> u64 {
    *x
}

fn main() {
    let v = read(Wrapper(0));
    assert!(v > 0);
}
