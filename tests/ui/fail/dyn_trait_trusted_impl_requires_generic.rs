//@compile-flags: -C debug-assertions=off

// `fail/dyn_trait_trusted_impl_requires.rs` at a generic impl.
use thrust_models::Model;
trait Tr {
    #[thrust::callable]
    fn m(&self, x: i32) -> i32;
}
struct W<T>(T);
impl<T: Model> Model for W<T> {
    type Ty = T::Ty;
}
#[thrust_macros::context]
impl<T: Model> Tr for W<T> {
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
    let w = W(1i32);
    t(&w);
}
