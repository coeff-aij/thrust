//@compile-flags: -C debug-assertions=off -A dead_code

// As `other_impl`, with the type a part of the variable's.

use std::marker::PhantomData;

use thrust_macros::{ensures, requires};
use thrust_models::{forall, model::Int, Model};

#[derive(PartialEq)]
struct One;

impl Model for One {
    type Ty = One;
}

struct NoModel;

struct W<T>(PhantomData<T>);

impl<T: Model> PartialEq for W<T> {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl<T: Model> Model for W<T> {
    type Ty = One;
}

impl Model for W<NoModel> {
    type Ty = Int;
}

#[requires(true)]
#[ensures(forall(|a: (W<U>, i64), b: (W<U>, i64)| a.0 == b.0))] //~ ERROR: may have another model at an instance
fn g<U>() {}

fn main() {
    g::<NoModel>();
    assert!(false);
}
