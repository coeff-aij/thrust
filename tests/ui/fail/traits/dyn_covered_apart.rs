//@error-in-other-file: which does not cover
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The trait's contract covers `dyn Tr`, through which `main` calls `m`, and not the packed `S`, whose `m` runs.

use thrust_macros::{ensures, requires};
use thrust_models::Model;

trait Good {}

trait Tr {
    fn m(&self) -> i64;
}

#[thrust::extern_spec_fn]
#[requires(true)]
#[ensures(result == 1)]
fn _extern_spec_m<T: Tr + Good + Model + ?Sized>(t: &T) -> i64 {
    <T as Tr>::m(t)
}

impl Good for dyn Tr {}

struct S;

impl Model for S {
    type Ty = S;
}

impl Tr for S {
    fn m(&self) -> i64 {
        2
    }
}

fn main() {
    let d: &dyn Tr = &S;
    assert!(d.m() == 1);
}
