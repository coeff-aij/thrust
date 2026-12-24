//@error-in-other-file: a constant holding a trait object
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A constant holding a trait object is not supported: the coercion that packed it is not
// analyzed.
use thrust_macros::ensures;
use thrust_models::Model;
trait Shape {
    #[ensures(result >= 3)]
    fn sides(&self) -> u32;
}

struct Tri;

impl Model for Tri {
    type Ty = ();
}

impl Shape for Tri {
    fn sides(&self) -> u32 {
        3
    }
}

const T: &dyn Shape = &Tri;

fn main() {
    let s: &dyn Shape = T;
    assert!(s.sides() >= 3);
}
