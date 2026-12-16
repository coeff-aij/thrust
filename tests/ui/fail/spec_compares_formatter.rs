//@compile-flags: -C debug-assertions=off -A unused-variables
use std::fmt;
use thrust_macros::{ensures, requires};
use thrust_models::Model;
// A `Formatter`'s model is opaque, as a trait object's is: the contract's `!=`, checked at the
// instance it is used at, would be false of every pair there.
#[derive(Clone, Copy)]
struct W<T>(T);
impl<T> Model for W<T> {
    type Ty = W<T>;
}

#[thrust::trusted]
#[requires(true)]
#[ensures(result != a)] //~ ERROR: cannot compare values of
fn other<T: Copy>(a: W<T>, b: W<T>) -> W<T> {
    b
}

#[thrust::callable]
fn show(f: &fmt::Formatter<'_>) -> fmt::Result {
    let _ = other(W(f), W(f));
    Ok(())
}

fn main() {}
