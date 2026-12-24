//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
use thrust_macros::{ensures, requires};
use thrust_models::Model;
#[derive(PartialEq)]
struct P {
    x: i64,
    y: i64,
}

impl Model for P {
    type Ty = Self;
}

#[requires(true)]
#[ensures(result.x == p.y && result.y == p.x)]
fn swap(p: P) -> P {
    P { x: p.y, y: p.x }
}

fn main() {
    let p = P { x: 3, y: 5 };
    let q = swap(p);
    assert!(q.x == 5 && q.y == 3);
}
