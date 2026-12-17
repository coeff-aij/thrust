//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A caller violates the `requires` of a method of an impl whose self type holds a function
// pointer with an elided lifetime.
use std::marker::PhantomData;
use thrust_models::Model;
trait Tr {
    fn m(&self, x: i32) -> i32;
}
struct H<F>(PhantomData<F>);
impl<F> Model for H<F> {
    type Ty = ((),);
}
impl Tr for H<fn(&i32) -> i32> {
    #[thrust_macros::requires(x > 0)]
    #[thrust_macros::ensures(result == x)]
    fn m(&self, x: i32) -> i32 {
        x
    }
}

fn main() {
    let h: H<fn(&i32) -> i32> = H(PhantomData);
    let _ = h.m(0);
}
