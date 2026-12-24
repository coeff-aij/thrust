//@check-pass
//@compile-flags: -C debug-assertions=off

// On a trait impl's method, `#[thrust::unreachable]` is the method's own contract, as one written
// under `#[thrust_macros::context]`, which must refine the trait's: here the trait's precondition
// is `false` too.

use thrust_macros::{ensures, requires};

trait Tr {
    #[requires(false)]
    #[ensures(true)]
    fn m(&self) -> i32;
}

struct S;

impl Tr for S {
    #[thrust::unreachable]
    fn m(&self) -> i32 {
        unimplemented!()
    }
}

fn main() {}
