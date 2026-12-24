//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

// In an `ensures`, a parameter denotes its argument, also after the body moves it out and assigns
// it again before a loop.
use thrust_macros::{ensures, requires};
use thrust_models::Model;
struct S {
    a: i64,
}

impl Model for S {
    type Ty = Self;
}

fn id(x: i64) -> i64 {
    x
}

#[requires(true)]
#[ensures(result == s.a)]
fn f(mut s: S) -> i64 {
    let t = s;
    s = S { a: id(t.a + 1) };
    let mut k: i64 = 0;
    while k < 1 {
        k += 1;
    }
    s.a
}

fn main() {}
