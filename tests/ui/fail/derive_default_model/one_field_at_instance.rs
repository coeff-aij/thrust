//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// At `T = bool` the model has the form of the one field, whose second component it then states
// more of.

use thrust_macros::{ensures, requires};
use thrust_models::Model;

struct Number(i64);

impl Model for Number {
    type Ty = <i64 as Model>::Ty;
}

impl Default for Number {
    #[thrust::callable]
    fn default() -> Self {
        Number(-1)
    }
}

#[derive(Default)]
struct V<T>((T, Number));

impl<T> Model for V<T> {
    type Ty = (<bool as Model>::Ty, <u64 as Model>::Ty);
}

#[requires((*v).1 >= 0)]
#[ensures(true)]
fn needs(v: &V<bool>) {}

fn main() {
    needs(&V::<bool>::default());
}
