//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The model is that of the one field besides the `PhantomData`.

use std::marker::PhantomData;

use thrust_macros::{ensures, requires};
use thrust_models::Model;

#[derive(Default)]
struct V<X>(PhantomData<X>, X);

impl Model for V<u64> {
    type Ty = <u64 as Model>::Ty;
}

#[requires(*v >= 0)]
#[ensures(true)]
fn needs(v: &V<u64>) {}

fn main() {
    let v = V::<u64>::default();
    needs(&v);
}
