//@check-pass
//@compile-flags: -C debug-assertions=off -A dead_code -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The law of `B` is proved by that of `A`, a type that is not a parameter of its impl.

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

impl L for A {
    #[predicate]
    fn r(self) -> bool {
        true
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
