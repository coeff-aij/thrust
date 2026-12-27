//@check-pass
//@compile-flags: -C debug-assertions=off -A dead_code -A unused_variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// As the failing test, where `U` has a model.

use thrust_macros::{ensures, requires};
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

#[requires(true)]
#[ensures(forall(|a: <U as P>::Assoc, b: <U as P>::Assoc| a == b))]
fn g<U: Model>() {}

fn main() {
    g::<i64>();
}
