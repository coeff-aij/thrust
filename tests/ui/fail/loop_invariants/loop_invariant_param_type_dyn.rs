//@compile-flags: -C debug-assertions=off

// An invariant's parameter written `&dyn Tr` is compared with the type of the variable it names;
// the message prints it as written.
use thrust_macros::{ensures, invariant, requires};
use thrust_models::Model;
trait Tr {}

struct A {
    x: i64,
}

impl Model for A {
    type Ty = A;
}

#[requires(n >= 0)]
#[ensures(result >= 0)]
fn f(n: i64) -> i64 {
    let mut p = A { x: 0 };
    let mut i = 0_i64;
    while i < n {
        invariant!(|p: &dyn Tr, i: i64| i >= 0); //~ ERROR: loop invariant gives `p` the type `&dyn Tr`, but `p` at the loop header has type `A`
        p.x -= 1;
        i += 1;
    }
    p.x
}

fn main() {}
