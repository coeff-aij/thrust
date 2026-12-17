//@check-pass
//@compile-flags: -Adead_code -Aunused -C debug-assertions=off
// A method of a trait impl with `requires` and `ensures` imported by `use`, written bare: the
// `context` the driver puts on the impl moves them off the method like the qualified ones.
use thrust_macros::{ensures, requires};
use thrust_models::Model;

trait Id {
    fn id(&self, x: i64) -> i64;
}

struct S;
impl Model for S {
    type Ty = ();
}

impl Id for S {
    #[requires(x >= 0)]
    #[ensures(result == x)]
    fn id(&self, x: i64) -> i64 {
        x
    }
}

fn main() {
    assert!(S.id(1) == 1);
}
