//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `fail/dyn_trait/dyn_trait_const.rs`: the constant holds a `&Tri`, packed where it is
// used.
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

const T: &Tri = &Tri;

fn main() {
    let s: &dyn Shape = T;
    assert!(s.sides() >= 3);
}
