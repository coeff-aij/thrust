//@check-pass
//@compile-flags: -C debug-assertions=off -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// Whether another impl may apply is asked at a closure's type, with an `Fn` bound on it.

#![allow(unused_variables)]

use std::marker::PhantomData;

use thrust_macros::{ensures, predicate, requires};
use thrust_models::Model;

struct S;

impl Model for S {
    type Ty = S;
}

struct NoModel(i64);

struct Of<F: ?Sized>(PhantomData<F>);

impl<F: ?Sized> Model for Of<F> {
    type Ty = Of<F>;
}

trait R<U, F> {
    #[predicate]
    fn r(x: i64) -> bool;
}

impl<F: Fn(i64) -> i64, U: Model> R<U, Of<F>> for S {
    #[predicate]
    fn r(x: i64) -> bool {
        true
    }
}

impl<F: Fn(i64) -> i64> R<NoModel, Of<F>> for S {
    #[predicate]
    fn r(x: i64) -> bool {
        true
    }
}

#[thrust::trusted]
#[requires(true)]
#[ensures(<S as R<U, Of<F>>>::r(x))]
fn g<U, F: Fn(i64) -> i64>(k: F, x: i64) {}

#[requires(true)]
#[ensures(true)]
fn f<U>(x: i64) {
    g::<U, _>(|y| y, x);
}

fn main() {
    f::<NoModel>(1);
}
