//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

// The twin of `pass/trust/unreachable_trait_impl.rs`: the trait's precondition is `true`, which the
// method's `false` does not refine, so a call through the trait (at a type parameter, through
// `dyn`, from std) cannot rely on the trait's contract at `S`.

use thrust_macros::{ensures, requires};

trait Tr {
    #[requires(true)]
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
