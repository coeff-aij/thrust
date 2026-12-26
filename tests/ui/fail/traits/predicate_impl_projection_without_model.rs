//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `R` has one impl, but its `V` is another type for a `U` without a model.

use thrust_macros::{ensures, predicate, requires};
use thrust_models::Model;

struct S;

impl Model for S {
    type Ty = S;
}

trait B {
    #[predicate]
    fn b() -> bool;
}

struct Yes;

impl Model for Yes {
    type Ty = Yes;
}

impl B for Yes {
    #[predicate]
    fn b() -> bool {
        true
    }
}

struct No;

impl Model for No {
    type Ty = No;
}

impl B for No {
    #[predicate]
    fn b() -> bool {
        false
    }
}

trait P {
    type Assoc;
}

impl<U: Model> P for U {
    type Assoc = Yes;
}

struct NoModel(i64);

impl P for NoModel {
    type Assoc = No;
}

trait R<U> {
    #[predicate]
    fn q() -> bool;
}

impl<U: P<Assoc = V>, V: B + Model> R<U> for S {
    #[predicate]
    fn q() -> bool {
        V::b()
    }
}

#[requires(true)]
#[ensures(<S as R<U>>::q())]
fn g<U>() {}

#[requires(!<S as R<U>>::q())]
#[ensures(true)]
fn f<U>() {
    g::<U>();
    assert!(false);
}

fn main() {
    f::<NoModel>();
}
