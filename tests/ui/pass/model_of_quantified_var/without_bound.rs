//@check-pass
//@compile-flags: -C debug-assertions=off -A dead_code -A unused_variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// Each type has the model of the value built from its parts, whether `NoModel` has a model or not.

use thrust_macros::{ensures, requires};
use thrust_models::{forall, model::{Int, Seq}, Model};

struct NoModel;

#[derive(PartialEq)]
struct Pair<T>(T, i64);

impl<T: Model> Model for Pair<T> {
    type Ty = Pair<<T as Model>::Ty>;
}

#[derive(PartialEq)]
struct Written<T>(i64, T);

impl<T: Model> Model for Written<T> {
    type Ty = (Int, <T as Model>::Ty);
}

#[requires(true)]
#[ensures(forall(|v: Vec<U>, s: Seq<U>, o: Option<(U, i64)>, r: &mut U|
    v.len() >= 0 && s.len() >= 0))]
fn of_std<U>() {}

#[requires(true)]
#[ensures(forall(|a: Pair<U>, b: Pair<U>| a.0 == b.0 && a.1 == b.1 ==> a == b))]
fn of_parts<U>() {}

#[requires(true)]
#[ensures(forall(|a: Written<U>, b: Written<U>| a.0 == b.0 && a.1 == b.1 ==> a == b))]
fn of_fields<U>() {}

fn main() {
    of_std::<NoModel>();
    of_parts::<NoModel>();
    of_fields::<NoModel>();
}
