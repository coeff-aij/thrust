//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_macros::ensures;
use thrust_models::Model;
// `sides` has no contract, so a call at `T` takes no type from the default body, which `Sq`
// overrides: it accepts any argument and says nothing of the result.
trait Shape {
    fn sides(&self) -> u32 {
        3
    }
}

struct Sq;

impl Model for Sq {
    type Ty = ();
}

impl Shape for Sq {
    fn sides(&self) -> u32 {
        2
    }
}

#[ensures(result >= 3)]
fn f<T: Shape>(s: &T) -> u32 {
    s.sides()
}

fn main() {
    f(&Sq);
}
