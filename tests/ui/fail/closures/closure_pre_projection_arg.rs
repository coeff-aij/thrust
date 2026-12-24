//@compile-flags: -C debug-assertions=off
// In a function analyzed once for all its type arguments, the closure takes an `I::Item`, which
// the context does not normalize; a `bool` is not one.
use thrust_macros::{ensures, requires};
use thrust_models::Model;
#[requires(thrust_macros::pre!(g(b)))] //~ ERROR: `pre!` passes a value of type `bool` where the callee takes `<I as std::iter::Iterator>::Item`
#[ensures(true)]
fn apply<I: Iterator, G: Fn(I::Item)>(i: I, g: G, b: bool)
where
    I::Item: Model,
{
}

fn main() {}
