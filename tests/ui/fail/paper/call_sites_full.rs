//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A unused-variables -A unused_parens -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The pass test of the same name with `client` promising a positive second component.
use thrust_macros::{context, ensures, predicate, requires};
use thrust_models::Model;

#[context]
trait A {
    #[requires(Self::p(x))]
    #[ensures(Self::p(result))]
    fn f(&self, x: i64) -> i64;
    #[predicate] fn p(x: i64) -> bool;
}
#[requires(T::p(x))] #[ensures(T::p(result))]
fn target<T: A>(a: &T, x: i64) -> i64 {
    let mut v = x; let mut i = 0;
    while i < 3 { v = a.f(v); i += 1; }
    v
}

#[derive(PartialEq)]
struct Pos;
impl Model for Pos { type Ty = Pos; }
#[derive(PartialEq)]
struct Neg;
impl Model for Neg { type Ty = Neg; }

#[context]
impl A for Pos {
    fn f(&self, x: i64) -> i64 { x + 1 }
    #[predicate] fn p(x: i64) -> bool { x > 0 }
}
#[context]
impl A for Neg {
    fn f(&self, x: i64) -> i64 { x - 1 }
    #[predicate] fn p(x: i64) -> bool { x < 0 }
}
#[ensures(result.0 > 0 && result.1 > 0)]
fn client() -> (i64, i64) {
    (target(&Pos, 1), target(&Neg, -1))
}

fn main() {}
