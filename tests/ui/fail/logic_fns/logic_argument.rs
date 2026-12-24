//@compile-flags: -Adead_code -C debug-assertions=off

// `#[thrust_macros::logic]` takes no argument. The error is the only one: the function is still
// declared, so its call type-checks.
use thrust_macros::{logic, requires};

#[logic(inline)] //~ ERROR: `logic` takes no argument
fn twice(x: i64) -> i64 {
    2 * x
}

#[requires(twice(x) > 0)]
fn f(x: i64) {}

fn main() {}
