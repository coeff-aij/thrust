//@error-in-other-file: Unsat
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The trait's contract covers `Tr<i64>` only. Calls through the trait object take it, and `i64`'s `m`, whose
// contract over every `A` says nothing, does not meet it.

use thrust_macros::{ensures, requires};
use thrust_models::Model;

trait Tr<A> {
    fn m(&self) -> i64 {
        1
    }
}

#[thrust::extern_spec_fn]
#[requires(true)]
#[ensures(result == 1)]
fn _extern_spec_m<T: Tr<i64> + Model>(t: &T) -> i64 {
    <T as Tr<i64>>::m(t)
}

#[thrust_macros::context]
impl<A: Model> Tr<A> for i64 {
    #[requires(true)]
    #[ensures(true)]
    fn m(&self) -> i64 {
        2
    }
}

fn main() {
    let d: &dyn Tr<i64> = &3_i64;
    assert!(d.m() == 1);
}
