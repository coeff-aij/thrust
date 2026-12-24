//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

// The twin of `pass/dyn_trait/dyn_trait_trusted_impl_requires.rs`: the trait gives `m` no contract,
// so code Thrust does not analyze may call it through the trait object with any argument, and the
// `requires` of the trusted `S::m` refines that omitted contract, `requires(true)`, as a verified
// method's does: `x > 0` does not hold of every argument, so packing `S` is refused.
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
    #[thrust_macros::requires(x > 0)]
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
