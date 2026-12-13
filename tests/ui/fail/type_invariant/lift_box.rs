//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_models::Model;
// A `Box`'s invariant is its content's: the caller passes a box whose content breaks it.
struct Even(i64);

impl Model for Even {
    type Ty = Self;
}

#[thrust_macros::context]
impl Invariant for Even {
    #[thrust_macros::predicate]
    fn invariant(self) -> bool {
        self.0 % 2 == 0
    }
}

#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result % 2 == 0)]
fn unbox(b: Box<Even>) -> i64 {
    b.0
}

fn main() {
    let b = Box::new(Even(7));
    unbox(b);
}
