//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// Section 3.2 of the paper: the generic `target` of `pass/paper/simple_loop.rs`, verified once,
// called at two implementations whose predicates differ (`x > 0` and `x < 0`); each call uses the
// contract of `target` with `T::p` replaced by that implementation's definition.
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
struct Pos;

impl Model for Pos {
    type Ty = Pos;
}

impl A for Pos {
    fn f(&self, x: i64) -> i64 {
        x + 1
    }

    #[predicate]
    fn p(x: i64) -> bool {
        x > 0
    }
}

#[derive(PartialEq)]
struct Neg;

impl Model for Neg {
    type Ty = Neg;
}

impl A for Neg {
    fn f(&self, x: i64) -> i64 {
        x - 1
    }

    #[predicate]
    fn p(x: i64) -> bool {
        x < 0
    }
}

#[ensures(result.0 > 0 && result.1 < 0)]
fn client() -> (i64, i64) {
    (target(&Pos, 1), target(&Neg, -1))
}

fn main() {
    let (a, b) = client();
    assert!(a > 0 && b < 0);
}
