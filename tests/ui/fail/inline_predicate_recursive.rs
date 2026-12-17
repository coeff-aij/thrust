//@compile-flags: -Adead_code -C debug-assertions=off

// Inline predicates that call each other would be expanded without end.
use thrust_macros::{ensures, predicate};

#[predicate(inline)]
fn even(x: i64) -> bool {
    x == 0 || odd(x - 1)
}

#[predicate(inline)]
fn odd(x: i64) -> bool {
    x != 0 && even(x - 1) //~ ERROR: an inline predicate cannot call itself, also not through other inline predicates
}

#[ensures(even(x))]
fn f(x: i64) {}

fn main() {
    f(0);
}
