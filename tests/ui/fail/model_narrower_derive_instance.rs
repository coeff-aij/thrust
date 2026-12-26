//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The derived `clone` of `Id<X>` is not analyzed at the instances whose model states more than the field
// does, where it may not use the field.

use thrust_macros::{ensures, requires};
use thrust_models::Model;

#[derive(Clone)]
struct Number(i64);

impl Model for Number {
    type Ty = (<i64 as Model>::Ty,);
}

#[derive(Clone)]
struct Id<X>(X);

impl Model for Id<i64> {
    type Ty = (<u64 as Model>::Ty,);
}

impl Model for Id<Number> {
    type Ty = ((<u64 as Model>::Ty,),);
}

#[requires((*id).0 >= 1)]
#[ensures(true)]
fn needs(id: &Id<i64>) {}

#[requires((*id).0.0 >= 0)]
#[ensures(true)]
fn needs_number(id: &Id<Number>) {}

#[thrust::callable]
fn clone(id: &Id<i64>, number: &Id<Number>) {
    needs(&id.clone());
    needs_number(&number.clone());
}

fn main() {}
