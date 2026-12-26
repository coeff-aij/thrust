//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

use thrust_models::model::{Final, Int};
use thrust_models::Model;

// Without `THRUST_THREADS=1` there is no handle of a thread, the only model of std that is a
// `Final`, so a `Model` over one says nothing that a `ghost!` may not read.
struct Kept(i64);

impl Model for Kept {
    type Ty = Final<Int>;
}

struct Holder {
    _kept: Kept,
    n: i64,
}

impl Model for Holder {
    type Ty = Int;
}

// The search for such a value does not end on this type, so its `Model` is not searched either.
#[allow(dead_code)]
struct Nest<T: 'static>(T, Option<&'static Nest<(T, T)>>);

impl<T> Model for Nest<T> {
    type Ty = Int;
}

fn main() {
    let holder = Holder { _kept: Kept(1), n: 2 };
    let _ = &holder;
}
