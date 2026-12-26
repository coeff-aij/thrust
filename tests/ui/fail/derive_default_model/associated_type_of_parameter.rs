//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The component at the place of the field is an associated type of the parameter, which may state more.

use thrust_macros::{ensures, requires};
use thrust_models::Model;

struct Number(i64);

impl Model for Number {
    type Ty = (<i64 as Model>::Ty,);
}

impl Default for Number {
    #[thrust::callable]
    fn default() -> Self {
        Number(-1)
    }
}

trait Counted {
    type Count: Model;
}

impl Counted for Number {
    type Count = (<u64 as Model>::Ty,);
}

#[derive(Default)]
struct V<T: Counted>(T);

impl<T: Counted> Model for V<T> {
    type Ty = (<<T as Counted>::Count as Model>::Ty,);
}

#[requires((*v).0.0 >= 0)]
#[ensures(true)]
fn needs(v: &V<Number>) {}

fn main() {
    let v = V::<Number>::default();
    needs(&v);
}
