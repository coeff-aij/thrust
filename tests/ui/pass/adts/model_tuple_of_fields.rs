//@check-pass
//@compile-flags: -C debug-assertions=off
use thrust_macros::{context, ensures};
use thrust_models::Model;
// A `Model` that is a tuple with a component per field has the shape of the struct, and the
// fields are read from its components.
use thrust_models::model::Int;

struct P {
    a: i64,
    b: i64,
}

impl Model for P {
    type Ty = (Int, Int);
}

#[context]
#[ensures(result == 3)]
fn sum() -> i64 {
    let p = P { a: 1, b: 2 };
    p.a + p.b
}

fn main() {
    assert!(sum() == 3);
}
