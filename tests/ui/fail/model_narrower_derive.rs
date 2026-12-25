//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// As `pass/model_narrower_derive.rs`, where the field's type has a `Clone` written by hand that
// returns another value. The derived `clone` of `Id` relies on the specification of `clone`, which
// that one is checked against.
use thrust_macros::{ensures, requires};
use thrust_models::Model;

struct Number(i64);

impl Model for Number {
    type Ty = <i64 as Model>::Ty;
}

impl Clone for Number {
    fn clone(&self) -> Self {
        Number(-1)
    }
}

#[derive(Clone)]
struct Id(Number);

impl Model for Id {
    type Ty = <u64 as Model>::Ty;
}

#[requires(*id >= 0)]
#[ensures(true)]
fn needs(id: &Id) {}

fn main() {
    let id = Id(Number(3));
    needs(&id.clone());
}
