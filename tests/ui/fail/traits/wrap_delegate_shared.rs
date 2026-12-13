//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60
use thrust_macros::{ensures, predicate, requires};
use thrust_models::Model;
trait A {
    #[requires(Self::p(*self, x))]
    #[ensures(Self::p(*self, result))]
    fn f(&self, x: i64) -> i64;

    #[requires(Self::p(*self, x))]
    fn g(&self, x: i64) -> i64;

    #[predicate]
    fn p(self, x: i64) -> bool;
}

struct W<I> {
    inner: I,
}

impl<I: Model> Model for W<I> {
    type Ty = (<I as Model>::Ty,);
}

impl<I> A for W<I>
where
    I: A + Model,
{
    #[predicate]
    fn p(self, x: i64) -> bool {
        I::p(self.0, x)
    }

    fn g(&self, x: i64) -> i64 {
        x
    }

    fn f(&self, x: i64) -> i64 {
        self.inner.g(x)
    }
}

fn main() {}
