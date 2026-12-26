//@check-pass
//@compile-flags: -C debug-assertions=off -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// As `predicate_impl_ruled_out_by_foreign_bound.rs`, where five impls lead from the bound of the other impl to
// one that `W<T>` does not have.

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

struct V<T>(T);

trait B1 {}

trait B2 {}

trait B3 {}

trait B4 {}

trait B5 {}

trait B6 {}

impl<T: B2> B1 for T {}

impl<T: B3> B2 for T {}

impl<T: B4> B3 for T {}

impl<T: B5> B4 for T {}

impl<T: B6> B5 for T {}

impl<T> B6 for V<T> {}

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

impl<I: B1> R<I> for S {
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
