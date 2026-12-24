//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `next` at a type parameter with an `IteratorSpec` bound: `None` means the iterator is completed.
use thrust_macros::{context, ensures, requires};
use thrust_models::Model;
#[context]
#[requires(I::inv(*it))]
#[ensures(result == false ==> I::completed(it))]
fn exhausted<I: IteratorSpec>(it: &mut I) -> bool
where
    I::Item: Model,
{
    match it.next() {
        None => true,
        Some(_) => false,
    }
}

fn main() {}
