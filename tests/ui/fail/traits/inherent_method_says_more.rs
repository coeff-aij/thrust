//@error-in-other-file: Unsat
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of the pass test: a call through `dyn` gives the trait's contract only.

use thrust_macros::{ensures, requires};

trait Shape {
    #[requires(true)]
    #[ensures(result >= 0)]
    fn area(&self) -> i64;
}

struct Unit;

impl thrust_models::Model for Unit {
    type Ty = ();
}

impl Unit {
    #[requires(true)]
    #[ensures(result == 1)]
    fn unit_area(&self) -> i64 {
        1
    }
}

impl Shape for Unit {
    fn area(&self) -> i64 {
        self.unit_area()
    }
}

fn main() {
    let unit = Unit;
    assert!(unit.unit_area() == 1);
    let shape: &dyn Shape = &unit;
    assert!(shape.area() >= 1);
}
