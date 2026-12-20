//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// Packing a type into a trait object needs a contract on the trait for every method of the
// vtable, also for one that is never called through the object. The twin is
// `pass/dyn_trait_contractless.rs`.
use thrust_macros::ensures;
use thrust_models::Model;
trait Shape {
    #[ensures(result >= 3)]
    fn sides(&self) -> u32;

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

fn main() { //~ ERROR: is packed into `dyn Shape`, whose method `Shape::corners` has no written contract
    let t = Tri;
    assert!(min_sides(&t) >= 3);
}
