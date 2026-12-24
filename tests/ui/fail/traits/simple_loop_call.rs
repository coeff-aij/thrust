//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60
use thrust_macros::{ensures, predicate, requires};
use thrust_models::Model;
trait A {
    #[requires(Self::p(x))]
    #[ensures(Self::p(result))]
    fn f(&self, x: i64) -> i64;

    #[predicate]
    fn p(x: i64) -> bool;
}

#[requires(T::p(x))]
#[ensures(T::p(result))]
fn target<T: A>(a: &T, x: i64) -> i64 {
    let mut v = x;
    let mut i = 0;
    while i < 3 {
        v = a.f(v);
        i += 1;
    }

    v
}

#[derive(PartialEq)]
struct B(i64);

impl Model for B {
    type Ty = B;
}

impl A for B {
    fn f(&self, x: i64) -> i64{
        x
    }

    #[predicate]
    fn p(x: i64) -> bool {
        x > 0
    }
}

fn main() {
    let b = B(0);
    let ret = target(&b, 0);
    assert!(ret > 0);
}
