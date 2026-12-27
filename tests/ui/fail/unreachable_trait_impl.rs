//@compile-flags: -C debug-assertions=off

// The twin of `pass/unreachable_trait_impl.rs`: the trait writes a contract, and the method's
// `#[thrust::unreachable]` is a second one.

use thrust_macros::{ensures, requires};

trait Tr {
    #[requires(true)]
    #[ensures(true)]
    fn m(&self) -> i32;
}

struct S;

impl Tr for S {
    #[thrust::unreachable]
    fn m(&self) -> i32 { //~ ERROR: has a contract of its own
        unimplemented!()
    }
}

fn main() {}
