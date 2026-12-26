//@check-pass
//@compile-flags: -C debug-assertions=off -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `W<T>` has no impl of `Iterator` for any `T`, so the impl that needs a model of `T` is the one meant.

#![allow(unused_variables)]

use thrust_macros::{ensures, predicate, requires};
use thrust_models::Model;

struct S;

impl Model for S {
    type Ty = S;
}

struct W<T>(T);

impl<T: Model> Model for W<T> {
    type Ty = W<T::Ty>;
}

trait R<A> {
    #[predicate]
    fn p(x: i64) -> bool;
}

impl<T: Model> R<W<T>> for S {
    #[predicate]
    fn p(x: i64) -> bool {
        true
    }
}

impl<I: Iterator> R<I> for S {
    #[predicate]
    fn p(x: i64) -> bool {
        false
    }
}

#[requires(true)]
#[ensures(<S as R<W<T>>>::p(x))]
fn g<T>(x: i64) {}

fn main() {
    g::<i64>(1);
}
