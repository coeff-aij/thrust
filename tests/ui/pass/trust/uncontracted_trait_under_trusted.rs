//@check-pass
//@compile-flags: -C debug-assertions=off
// The twin of `fail/trust/uncontracted_trait_under_trusted.rs`.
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
        let _ = self;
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
