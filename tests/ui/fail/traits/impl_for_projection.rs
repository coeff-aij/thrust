//@error-in-other-file: Unsat
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The trait's contract covers `Pair<_, i64>` only, which the impl for `Pair<I, I::Item>` reaches at
// `Range<i64>`. The contract of its `m`, over every `I`, does not meet it.

use std::ops::Range;
use thrust_macros::{ensures, post, requires};
use thrust_models::Model;

trait Tr {
    fn m(x: i64) -> i64 {
        1
    }
}

#[thrust::extern_spec_fn]
#[requires(true)]
#[ensures(result == 1)]
fn _extern_spec_m<A: Model>(x: i64) -> i64
where
    Pair<A, i64>: Tr,
{
    <Pair<A, i64> as Tr>::m(x)
}

struct Pair<A, B> {
    a: A,
    b: B,
}

impl<A: Model, B: Model> Model for Pair<A, B> {
    type Ty = Pair<A::Ty, B::Ty>;
}

#[thrust_macros::context]
impl<I: Iterator + Model> Tr for Pair<I, I::Item> {
    #[requires(true)]
    #[ensures(true)]
    fn m(x: i64) -> i64 {
        2
    }
}

#[requires(true)]
#[ensures(post!(<T as Tr>::m(x), result))]
fn g<T: Tr + Model>(x: i64) -> i64 {
    <T as Tr>::m(x)
}

fn main() {
    assert!(g::<Pair<Range<i64>, i64>>(0) == 1);
}
