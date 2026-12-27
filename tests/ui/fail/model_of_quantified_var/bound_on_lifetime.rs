//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A dead_code -A unused_variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The bound of the impl of `Model` never holds, for a lifetime, which the logic does not have: `W<X>` has the
// model there. What rustc knows of the impl at a type parameter does not say so.

use std::marker::PhantomData;

use thrust_macros::{ensures, requires};
use thrust_models::{forall, model::Int, Model};

struct X;

impl Model for X {
    type Ty = ();
}

struct Holder<T>(PhantomData<T>);

trait Outlives<'a> {}

impl<'a> Outlives<'a> for Holder<X> where 'a: 'static {}

struct W<T>(PhantomData<T>);

impl<T> PartialEq for W<T> {
    #[thrust::trusted]
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl Model for W<X>
where
    for<'a> Holder<X>: Outlives<'a>,
{
    type Ty = Int;
}

#[requires(true)]
#[ensures(forall(|a: W<U>, b: W<U>| a == b))]
fn g<U>() {}

fn main() {
    g::<X>();
    assert!(false);
}
