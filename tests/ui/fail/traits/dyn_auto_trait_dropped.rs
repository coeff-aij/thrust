//@error-in-other-file: which does not cover
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The trait's contract covers `dyn Tr`, through which `main` calls `m`, and not the `dyn Tr + Send` it is made of,
// so nothing checked `S`'s `m` against it.

use thrust_macros::{ensures, requires};
use thrust_models::Model;

trait Tr {
    fn m(&self) -> i64 {
        1
    }
}

#[thrust::extern_spec_fn]
#[requires(true)]
#[ensures(result == 1)]
fn _extern_spec_m(t: &dyn Tr) -> i64 {
    <dyn Tr as Tr>::m(t)
}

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
    let a: Box<dyn Tr + Send> = Box::new(S);
    let d: Box<dyn Tr> = a;
    assert!(d.m() == 1);
}
