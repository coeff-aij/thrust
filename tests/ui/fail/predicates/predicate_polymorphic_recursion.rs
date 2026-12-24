//@compile-flags: -Adead_code -C debug-assertions=off

// A predicate that calls itself at larger type arguments would be defined at ever new instances.
use thrust_macros::{ensures, predicate};

#[predicate] //~ ERROR: a predicate or logic function calls itself at growing type arguments
fn n<T>(x: i64) -> bool {
    x == 0 || n::<Option<T>>(x - 1)
}

#[ensures(n::<i64>(x))]
fn f(x: i64) {}

fn main() {}
