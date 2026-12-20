//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_VERIFY_ONLY=main

// `fail/dyn_trait_trusted_impl_requires.rs` with `S::m` outside `THRUST_VERIFY_ONLY`.
use thrust_models::Model;
trait Tr {
    #[thrust::callable]
    fn m(&self, x: i32) -> i32;
}
struct S;
impl Model for S {
    type Ty = ();
}
#[thrust_macros::context]
impl Tr for S {
    #[thrust_macros::requires(x > 0)]
    #[thrust_macros::ensures(true)]
    fn m(&self, x: i32) -> i32 { //~ ERROR: has a contract of its own
        x
    }
}
#[thrust::trusted]
#[thrust::callable]
fn t(x: &dyn Tr) -> i32 {
    x.m(0)
}
fn main() {
    let s = S;
    t(&s);
}
