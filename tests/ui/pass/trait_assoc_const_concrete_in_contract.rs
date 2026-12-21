//@check-pass
//@compile-flags: -C debug-assertions=off

// An associated const at a concrete type has a value in a contract.
use thrust_macros::{context, ensures};
trait Tr {
    const K: i64;
}

struct B;

impl Tr for B {
    const K: i64 = 1;
}

#[context]
#[ensures(result == <B as Tr>::K)]
fn get() -> i64 {
    1
}

fn main() {
    assert!(get() == 1);
}
