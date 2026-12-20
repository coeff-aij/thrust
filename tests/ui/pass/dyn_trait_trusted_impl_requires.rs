//@check-pass
//@compile-flags: -C debug-assertions=off

// The twin of `fail/dyn_trait_trusted_impl_requires.rs`: the trusted `S::m` takes the trait's
// contract, so `S` may be packed into the trait object.
use thrust_models::Model;
trait Tr {
    #[thrust::callable]
    fn m(&self, x: i32) -> i32;
}
struct S;
impl Model for S {
    type Ty = ();
}
impl Tr for S {
    #[thrust::trusted]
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
