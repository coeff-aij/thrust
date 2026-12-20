//@compile-flags: -C debug-assertions=off

// The twin of `pass/dyn_trait_trusted_impl_requires.rs`: the trait writes `m`'s contract, so the
// `requires` of the trusted `S::m` is a second one: an error.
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
    #[thrust::trusted]
    #[thrust_macros::requires(x > 0)]
    #[thrust_macros::ensures(true)]
    fn m(&self, x: i32) -> i32 { //~ ERROR: has a contract of its own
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
