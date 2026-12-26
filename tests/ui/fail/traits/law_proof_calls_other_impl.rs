//@compile-flags: -C debug-assertions=off -A dead_code -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The laws of `A` and `B` are proved by each other, and neither holds.

use thrust_macros::{context, ensures, law, predicate, requires};
use thrust_models::Model;

trait L: Model {
    #[predicate]
    fn r(self) -> bool;

    #[law]
    #[ensures(Self::r(*x))]
    fn always(x: &Self) {}
}

struct A(i64);

impl Model for A {
    type Ty = A;
}

struct B(A);

impl Model for B {
    type Ty = B;
}

impl L for A { //~ ERROR: a law may be proved by itself
    #[predicate]
    fn r(self) -> bool {
        false
    }

    #[law]
    fn always(x: &A) {
        let b = B(A(x.0));
        <B as L>::always(&b)
    }
}

impl L for B {
    #[predicate]
    fn r(self) -> bool {
        <A as L>::r(self.0)
    }

    #[law]
    fn always(x: &B) {
        <A as L>::always(&x.0)
    }
}

#[context]
#[requires(true)]
#[ensures(T::r(*x))]
fn f<T: L>(x: &T) {}

#[requires(true)]
#[ensures(<A as L>::r(x.0))]
fn g(x: &B) {
    f(x)
}

fn main() {
    g(&B(A(1)));
}
