//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The model of another form states no range.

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
struct V<'a>(Number, bool, PhantomData<&'a u8>);

impl<'a> Model for V<'a> {
    type Ty = thrust_models::model::Int;
}

#[thrust::trusted]
#[requires(true)]
#[ensures(result == *v)]
fn number(v: &V<'_>) -> i64 {
    (v.0).0
}

fn main() {
    let v = V::default();
    let n = number(&v);
    assert!(n == number(&v));
}
