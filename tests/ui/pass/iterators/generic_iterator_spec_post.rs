//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `post!` of `Iterator::next` at a type parameter `I: IteratorSpec` is the contract std.rs gives
// it there, which the call in the body takes too; `pre!` is its precondition, `inv` once
// `next` requires it.
use thrust_macros::{ensures, requires};
use thrust_models::Model;
#[requires(thrust_macros::pre!(<I as Iterator>::next(it)))]
#[ensures(thrust_macros::post!(<I as Iterator>::next(it), result))]
fn step<I>(it: &mut I) -> Option<I::Item>
where
    I: IteratorSpec,
    I::Item: Model,
{
    it.next()
}

fn main() {}
