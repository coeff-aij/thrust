//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// `<U as P>::Assoc` has one value only where `U` has a model.

use thrust_macros::{ensures, predicate, requires};
use thrust_models::{forall, Model};

#[derive(PartialEq)]
struct One;

impl Model for One {
    type Ty = One;
}

struct NoModel(i64);

#[derive(PartialEq)]
struct Many(i64);

impl Model for Many {
    type Ty = Many;
}

trait P {
    type Assoc: Model<Ty = Self::Assoc> + PartialEq;
}

impl<U: Model> P for U {
    type Assoc = One;
}

impl P for NoModel {
    type Assoc = Many;
}

#[predicate]
fn one_value<U: P>() -> bool {
    forall(|a: <U as P>::Assoc, b: <U as P>::Assoc| a == b)
}

#[requires(true)]
#[ensures(one_value::<U>())]
fn g<U>() {}

fn main() {
    g::<NoModel>();
    assert!(false);
}
