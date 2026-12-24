//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_VERIFY_ONLY=main

// `fail/dyn_trait/dyn_trait_trusted_impl_requires.rs` with `S::m` outside `THRUST_VERIFY_ONLY`: a
// method there with a written contract is trusted for it, so its own `requires` must hold of every
// argument when `main` packs `S` into the trait object.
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
    #[thrust_macros::requires(x > 0)]
    #[thrust_macros::ensures(true)]
    fn m(&self, x: i32) -> i32 {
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
