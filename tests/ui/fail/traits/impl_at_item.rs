//@error-in-other-file: Unsat
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The adapter implements `Tr<I::Item>`, which at `Range<i64>` is `Tr<i64>`, the only one the trait's contract
// covers. The contract of its `m`, over every `I`, does not meet it.

use std::ops::Range;
use thrust_macros::{ensures, post, requires};
use thrust_models::Model;

trait Tr<A> {
    fn m(x: i64) -> i64 {
        1
    }
}

#[thrust::extern_spec_fn]
#[requires(true)]
#[ensures(result == 1)]
fn _extern_spec_m<T: Tr<i64> + Model>(x: i64) -> i64 {
    <T as Tr<i64>>::m(x)
}

struct Ad<I> {
    it: I,
}

impl<I: Model> Model for Ad<I> {
    type Ty = Ad<I::Ty>;
}

#[thrust_macros::context]
impl<I: Iterator + Model> Tr<I::Item> for Ad<I> {
    #[requires(true)]
    #[ensures(true)]
    fn m(x: i64) -> i64 {
        2
    }
}

#[requires(true)]
#[ensures(post!(<T as Tr<A>>::m(x), result))]
fn g<T: Tr<A> + Model, A: Model>(x: i64) -> i64 {
    <T as Tr<A>>::m(x)
}

fn main() {
    assert!(g::<Ad<Range<i64>>, i64>(0) == 1);
}
