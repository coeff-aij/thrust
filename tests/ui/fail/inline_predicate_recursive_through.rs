//@compile-flags: -Adead_code -C debug-assertions=off

// A predicate that calls itself through an inline predicate would be a recursive definition
// without a variant.
use thrust_macros::{ensures, predicate};

#[predicate(inline)]
fn even(x: i64) -> bool {
    x == 0 || odd(x - 1) //~ ERROR: a predicate or logic function cannot call itself through an inline predicate
}

#[predicate]
fn odd(x: i64) -> bool {
    x != 0 && even(x - 1)
}

#[ensures(odd(x))]
fn f(x: i64) {}

fn main() {}
