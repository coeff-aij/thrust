//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// Every method of a trait object's vtable has a contract on the trait.
use thrust_macros::ensures;
use thrust_models::Model;
trait Shape {
    #[ensures(result >= 3)]
    fn sides(&self) -> u32;

    #[ensures(result >= 3)]
    fn corners(&self) -> u32;
}

struct Tri;

impl Model for Tri {
    type Ty = ();
}

impl Shape for Tri {
    fn sides(&self) -> u32 {
        3
    }

    fn corners(&self) -> u32 {
        3
    }
}

fn min_sides(s: &dyn Shape) -> u32 {
    s.sides()
}

fn main() {
    let t = Tri;
    assert!(min_sides(&t) >= 3 && t.corners() >= 3);
}
