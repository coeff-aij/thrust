//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// Over `T` the model has another form than the field. At `T = bool`, where the derive is used, it has
// the same.

use thrust_macros::{ensures, requires};
use thrust_models::Model;

#[derive(Default)]
struct V<T>((T, u64));

impl<T> Model for V<T> {
    type Ty = (<bool as Model>::Ty, <u64 as Model>::Ty);
}

#[requires((*v).1 >= 0)]
#[ensures(true)]
fn needs(v: &V<bool>) {}

fn main() {
    needs(&V::<bool>::default());
}
