//@check-pass
//@compile-flags: -Adead_code -Aunused -C debug-assertions=off
// A method of a trait impl with another tool's `other::requires` keeps it: only Thrust's
// `requires` and `ensures`, bare or as `thrust_macros::..`, are taken off the method. The loader
// still puts `context` on the impl, which is harmless.
#![register_tool(other)]

use thrust_models::Model;

trait Id {
    fn id(&self, x: i64) -> i64;
}

struct S;
impl Model for S {
    type Ty = ();
}

impl Id for S {
    #[other::requires(whatever)]
    fn id(&self, x: i64) -> i64 {
        x
    }
}

fn main() {
    assert!(S.id(1) == 1);
}
