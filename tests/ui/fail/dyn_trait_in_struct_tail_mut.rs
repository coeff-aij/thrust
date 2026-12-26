//@error-in-other-file: trait objects are made only as
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `dyn_trait_in_struct_tail` through `&mut`.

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

impl Tr for *const u8 {
    fn m(&self) -> i64 {
        2
    }
}

#[thrust::trusted]
#[thrust::callable]
fn ptr() -> *const u8 {
    std::ptr::null()
}

struct W<U, T: ?Sized> {
    u: U,
    t: T,
}

fn main() {
    let mut w: W<Option<Box<dyn Tr>>, *const u8> = W { u: None, t: ptr() };
    let d: &mut W<Option<Box<dyn Tr>>, dyn Tr> = &mut w;
    assert!(d.t.m() == 1);
}
