//@check-pass
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The trait's contract covers `dyn Tr`, through which `main` calls `m`, the `dyn Tr + Send` it is made of, and `S`,
// whose `m` runs.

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
fn _extern_spec_m<T: Tr + Model + ?Sized>(t: &T) -> i64 {
    <T as Tr>::m(t)
}

struct S;

impl Model for S {
    type Ty = S;
}

impl Tr for S {
    fn m(&self) -> i64 {
        1
    }
}

fn main() {
    let a: Box<dyn Tr + Send> = Box::new(S);
    let d: Box<dyn Tr> = a;
    assert!(d.m() == 1);
}
