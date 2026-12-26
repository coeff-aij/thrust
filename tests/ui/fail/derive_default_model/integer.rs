//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The default of an integer is 0, and not another value.
use thrust_macros::{ensures, requires};
use thrust_models::Model;

#[derive(Default)]
struct Id(i64);

impl Model for Id {
    type Ty = (<u64 as Model>::Ty,);
}

#[requires((*id).0 >= 0)]
#[ensures(true)]
fn needs(id: &Id) {}

fn main() {
    let id = Id::default();
    needs(&id);
    assert!(i64::default() > 0);
}
