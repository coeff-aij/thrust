//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use thrust_models::model::{Final, Int};
use thrust_models::Model;

// The model of the handle of a thread is a `Final` too, whose value `Holder`'s does not show.
struct Kept(i64);

impl Model for Kept {
    type Ty = Final<Int>;
}

struct Holder {
    _kept: Kept,
    n: i64,
}

impl Model for Holder { //~ ERROR: `Holder` holds a value modelled by a `model::Final<_>`
    type Ty = Int;
}

fn main() {
    let holder = Holder { _kept: Kept(1), n: 2 };
    let _ = &holder;
}
