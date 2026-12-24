//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
// An impl of a trait method without a contract that a trusted generic body calls through its
// bound is checked under `requires(true)`.
use thrust_macros::{ensures, requires};
use thrust_models::Model;
trait Tr {
    fn m(&self);
}

struct S;

impl Model for S {
    type Ty = Self;
}

impl Tr for S {
    fn m(&self) {
        assert!(false);
    }
}

#[thrust::trusted]
#[requires(true)]
#[ensures(true)]
fn t<T: Tr>(x: &T) {
    x.m()
}

fn main() {
    t(&S)
}
