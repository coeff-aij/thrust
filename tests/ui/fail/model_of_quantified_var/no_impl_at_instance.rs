//@compile-flags: -C debug-assertions=off -A dead_code

// `W<NoModel>` has no model and is the pair of its fields, so its values are not all equal.

use std::marker::PhantomData;

use thrust_macros::{ensures, requires};
use thrust_models::{forall, Model};

#[derive(PartialEq)]
struct One;

impl Model for One {
    type Ty = One;
}

struct NoModel;

struct W<T>(i64, PhantomData<T>);

impl<T: Model> PartialEq for W<T> {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl<T: Model> Model for W<T> {
    type Ty = One;
}

#[requires(true)]
#[ensures(forall(|a: W<U>, b: W<U>| a == b))] //~ ERROR: may have another model at an instance
fn g<U>() {}

fn main() {
    g::<NoModel>();
    assert!(false);
}
