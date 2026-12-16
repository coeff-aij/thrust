//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off

use thrust_macros::{ensures, requires};
struct Inner {
    c: i64,
}

impl thrust_models::Model for Inner {
    type Ty = Self;
}

struct Outer {
    b: Inner,
}

impl thrust_models::Model for Outer {
    type Ty = Self;
}

#[requires(a.b.c == 42)]
#[ensures(true)]
fn test(a: Outer) {
    assert!(a.b.c == 43);
}

fn main() {
    test(Outer { b: Inner { c: 42 } });
}
