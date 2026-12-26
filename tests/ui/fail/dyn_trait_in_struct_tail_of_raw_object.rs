//@error-in-other-file: trait objects are made only as
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The last field made a `dyn Tr` is itself a pointer to one, so the source holds the same trait object.

use thrust_macros::{ensures, requires};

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

impl Tr for *const dyn Tr {
    fn m(&self) -> i64 {
        2
    }
}

struct V<T: ?Sized> {
    t: T,
}

#[thrust::callable]
fn call(v: &V<*const dyn Tr>) {
    let d: &V<dyn Tr> = v;
    assert!(d.t.m() == 1);
}

fn main() {}
