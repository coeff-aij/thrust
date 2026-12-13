//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_models::Model;
// The invariant is a contract of the function: a body that leaves it broken at its exit is
// rejected.
struct SumTo10 {
    a: i64,
    b: i64,
}

impl Model for SumTo10 {
    type Ty = Self;
}

#[thrust_macros::context]
impl Invariant for SumTo10 {
    #[thrust_macros::predicate]
    fn invariant(self) -> bool {
        self.a + self.b == 10
    }
}

#[thrust_macros::requires(true)]
#[thrust_macros::ensures(true)]
fn shift(s: &mut SumTo10) {
    let a = &mut s.a;
    *a += 1;
}

fn main() {}
