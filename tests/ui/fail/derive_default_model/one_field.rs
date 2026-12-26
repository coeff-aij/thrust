//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The model is that of the one field besides the `PhantomData`.

use std::marker::PhantomData;

use thrust_macros::{ensures, requires};
use thrust_models::Model;

struct Number(i64);

impl Model for Number {
    type Ty = <i64 as Model>::Ty;
}

impl Default for Number {
    #[thrust::callable]
    fn default() -> Self {
        Number(-1)
    }
}

#[derive(Default)]
struct V<X>(PhantomData<X>, X);

impl Model for V<Number> {
    type Ty = <u64 as Model>::Ty;
}

#[requires(*v >= 0)]
#[ensures(true)]
fn needs(v: &V<Number>) {}

fn main() {
    let v = V::<Number>::default();
    needs(&v);
}
