//@error-in-other-file: Unsat
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `pack` makes a trait object of any `T`. The default body of `m` runs for `S`, and does not meet the trait's
// contract of `Tr<i64>`, which the call through the object takes.

use thrust_macros::{ensures, requires};
use thrust_models::Model;

trait Tr<A> {
    fn m(&self) -> i64 {
        2
    }
}

#[thrust::extern_spec_fn]
#[requires(true)]
#[ensures(result == 1)]
fn _extern_spec_m<T: Tr<i64> + Model>(t: &T) -> i64 {
    <T as Tr<i64>>::m(t)
}

struct S;

impl Model for S {
    type Ty = S;
}

impl Tr<i64> for S {}

#[requires(true)]
#[ensures(true)]
fn pack<T: Tr<i64> + Model>(t: &T) -> &dyn Tr<i64> {
    t
}

fn main() {
    let d = pack(&S);
    assert!(d.m() == 1);
}
