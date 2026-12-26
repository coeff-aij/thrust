//@error-in-other-file: Unsat
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The trait's contract covers `m::<i64>` only, which `g` calls as `m::<I::Item>`. The contract of `S`'s `m`, over
// every `B`, does not meet it.

use std::ops::Range;
use thrust_macros::{ensures, post, requires};
use thrust_models::Model;

trait Tr {
    fn m<B: Model>(x: i64) -> i64 {
        1
    }
}

#[thrust::extern_spec_fn]
#[requires(true)]
#[ensures(result == 1)]
fn _extern_spec_m<T: Tr + Model>(x: i64) -> i64 {
    <T as Tr>::m::<i64>(x)
}

struct S;

impl Model for S {
    type Ty = S;
}

#[thrust_macros::context]
impl Tr for S {
    #[requires(true)]
    #[ensures(true)]
    fn m<B: Model>(x: i64) -> i64 {
        2
    }
}

#[requires(true)]
#[ensures(post!(<T as Tr>::m::<I::Item>(x), result))]
fn g<T: Tr + Model, I: Iterator + Model>(x: i64) -> i64
where
    I::Item: Model,
{
    <T as Tr>::m::<I::Item>(x)
}

fn main() {
    assert!(g::<S, Range<i64>>(0) == 1);
}
