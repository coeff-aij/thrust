//@check-pass
//@compile-flags: -C debug-assertions=off

// The twin of `fail/dyn_trait/dyn_trait_trusted_impl_requires.rs`: the `requires` of the trusted
// `S::m` holds of every argument, so `S` may be packed into the trait object.
use thrust_models::Model;
trait Tr {
    fn m(&self, x: i32) -> i32;
}
struct S;
impl Model for S {
    type Ty = ();
}
#[thrust_macros::context]
impl Tr for S {
    #[thrust::trusted]
    #[thrust_macros::requires(true)]
    #[thrust_macros::ensures(true)]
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
