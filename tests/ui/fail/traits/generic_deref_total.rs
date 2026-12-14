//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A call of `Deref::deref` at a type parameter is analysed as accepting any argument, so the
// impl an instance reaches has to.
use thrust_macros::{ensures, requires};
use thrust_models::Model;
use std::ops::Deref;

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
#[requires((*w).0 > 0)]
#[ensures(*result == (*w).0)]
fn _extern_spec_wrapper_deref(w: &Wrapper) -> &u64 {
    <Wrapper as Deref>::deref(w)
}

#[thrust::callable]
fn read<F: Deref<Target = u64> + Copy>(x: F) -> u64 {
    *x
}

fn main() {
    read(Wrapper(0));
}
