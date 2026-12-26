//@check-pass
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The contract of `i64`'s `m` gives the trait's at `Tr<i64>`, which calls through the trait object take.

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
    #[ensures(result == 1)]
    fn m(&self) -> i64 {
        1
    }
}

fn main() {
    let d: &dyn Tr<i64> = &3_i64;
    assert!(d.m() == 1);
}
