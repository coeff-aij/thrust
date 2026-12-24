//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
// A variable a `macro_rules!` call declares under a name the caller gives shadows the typed
// variable before it, which `#[thrust_macros::context]` does not see: the binder it fills has the
// outer variable's type, and the formula reads the variable Rust's scoping gives the name, the
// inner one.
use thrust_macros::ensures;

macro_rules! declare_two {
    ($x:ident) => {
        let $x: i64 = 2;
    };
}

#[ensures(result == 2)]
fn macro_shadow() -> i64 {
    let x: i64 = 1;
    declare_two!(x);
    thrust_macros::proof_assert!(x == 1);
    x
}

fn main() {}
