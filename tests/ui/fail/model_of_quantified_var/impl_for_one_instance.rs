//@compile-flags: -C debug-assertions=off -A dead_code

// `W<U>` has no model where the formula stands, and `W<NoModel>` has one with more values than its
// field.

use std::marker::PhantomData;

use thrust_macros::{ensures, requires};
use thrust_models::{forall, model::Int, Model};

struct NoModel;

struct W<T>(PhantomData<T>);

impl<T> PartialEq for W<T> {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl Model for W<NoModel> {
    type Ty = Int;
}

#[requires(true)]
#[ensures(forall(|a: W<U>, b: W<U>| a == b))] //~ ERROR: may have another model at an instance
fn g<U>() {}

fn main() {
    g::<NoModel>();
    assert!(false);
}
