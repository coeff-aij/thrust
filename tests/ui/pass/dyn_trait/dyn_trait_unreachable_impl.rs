//@check-pass
//@compile-flags: -C debug-assertions=off

// The twin of `fail/dyn_trait/dyn_trait_unreachable_impl.rs`: a method a trait object may run from
// code Thrust does not analyze must accept every argument, so `S::m`, whose parameters need no
// `Model` either way, is written `#[thrust::trusted]` `#[thrust::callable]` rather than
// `#[thrust::unreachable]`.
use thrust_models::Model;
trait Tr {
    fn m(&self, x: i32) -> i32;
}
struct S;
impl Model for S {
    type Ty = ();
}
impl Tr for S {
    #[thrust::trusted]
    #[thrust::callable]
    fn m(&self, x: i32) -> i32 {
        unimplemented!()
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
