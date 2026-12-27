//@error-in-other-file: Unsat
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The adapter implements `Tr<I::Item>` without a contract, so its `m` has the trait's at `Range<i64>`, where it
// is `Tr<i64>`, and its body returns another value.

use std::ops::Range;
use thrust_macros::{ensures, requires};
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

impl<I: Iterator + Model> Tr<I::Item> for Ad<I> {
    fn m(x: i64) -> i64 {
        2
    }
}

#[requires(true)]
#[ensures(result == 1)]
fn one<T: Tr<i64> + Model>(x: i64) -> i64 {
    <T as Tr<i64>>::m(x)
}

fn main() {
    assert!(one::<Ad<Range<i64>>>(0) == 1);
}
