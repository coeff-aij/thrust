//@error-in-other-file: Unsat
//@compile-flags: -C overflow-checks=on -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_macros::{ensures, requires};
use thrust_models::Model;
// In a specification, `p.x` of a `&mut P` is a field of the current value, `(*p).x`.
struct P {
    x: i64,
    y: i64,
}

impl Model for P {
    type Ty = P;
}

#[requires(0 <= p.x && p.x < 100)]
#[ensures((!p).x == p.x + 2 && (!p).y == p.y)]
fn inc(p: &mut P) {
    p.x += 1;
}

fn main() {}
