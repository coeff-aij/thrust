//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `W`'s `m` is `FnMut`-bounded through its impl's parameter and its trait contract cannot state `F`'s precondition or result, so the generic body is verified once over `F`
// without them, and Thrust refutes it: `m`'s body asserts on the result of `F` at 1. A specification that needs those facts must state them
// in the contract of a generic function (`pre!`, `post!`, `hist_inv!`); a trait contract cannot, and
// an instance is not analyzed again at the closure.
use thrust_macros::{ensures, requires};
use thrust_models::{Model, model::Closure};
trait Tr {
    #[requires(true)]
    #[ensures(true)]
    fn m(&mut self) -> i32;
}
struct W<F>(F);
impl<F> Model for W<F> {
    type Ty = Closure<F>;
}
impl<F: FnMut(i32) -> i32> Tr for W<F> {
    fn m(&mut self) -> i32 {
        let r = (self.0)(1);
        assert!(r != 0);
        r
    }
}
#[thrust::callable]
fn h<T: Tr>(mut t: T) -> i32 {
    t.m()
}
#[thrust::callable]
fn caller() {
    let k = 1;
    h(W(|x: i32| {
        let _k = k;
        x + 1
    }));
}
#[thrust::callable]
fn other() {
    let mut n = 0;
    W(|x: i32| { n += 1; x + 1 }).m();
}
fn main() {}
