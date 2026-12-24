//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_macros::{ensures, logic};
use thrust_models::Model;
#[derive(PartialEq)]
enum Wrapped {
    Zero,
    Value(i64),
}

impl Model for Wrapped {
    type Ty = Wrapped;
}

#[logic]
fn reset(_w: Wrapped) -> Wrapped {
    Wrapped::Zero
}

#[ensures(result == reset(w))]
fn clear(w: Wrapped) -> Wrapped {
    w
}

fn main() {
    let _ = clear(Wrapped::Value(1));
}
