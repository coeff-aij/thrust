//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The impl of `R` needs a model of `V`, which `i64` has. The predicate's own argument `<U as P>::Assoc` is `Yes`
// only where `U` has one too.

#![allow(unused_variables)]

use thrust_macros::{ensures, predicate, requires};
use thrust_models::Model;

struct NoModel(i64);

struct Yes;

impl Model for Yes {
    type Ty = Yes;
}

struct No;

impl Model for No {
    type Ty = No;
}

trait B {
    #[predicate]
    fn b(x: i64) -> bool;
}

impl B for Yes {
    #[predicate]
    fn b(x: i64) -> bool {
        true
    }
}

impl B for No {
    #[predicate]
    fn b(x: i64) -> bool {
        false
    }
}

trait P {
    type Assoc: B + Model;
}

impl<U: Model> P for U {
    type Assoc = Yes;
}

impl P for NoModel {
    type Assoc = No;
}

trait R {
    #[predicate]
    fn q<Y: B>(x: i64) -> bool;
}

impl<T: Model> R for Option<T> {
    #[predicate]
    fn q<Y: B>(x: i64) -> bool {
        <Y as B>::b(x)
    }
}

#[predicate]
fn at<U: P, V>(x: i64) -> bool {
    <Option<V> as R>::q::<<U as P>::Assoc>(x)
}

#[requires(true)]
#[ensures(at::<U, V>(x))]
fn g<U, V>(x: i64) {}

#[requires(!at::<U, V>(x))]
#[ensures(true)]
fn f<U, V>(x: i64) {
    g::<U, V>(x);
    assert!(false);
}

fn main() {
    f::<NoModel, i64>(1);
}
