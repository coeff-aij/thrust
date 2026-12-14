//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60
use thrust_macros::{ensures, predicate, requires};
use thrust_models::{FnParam, Model};
trait A {
    #[requires(Self::p(*self))]
    #[ensures(Self::p(!self))]
    fn f(&mut self);
    #[requires(true)]
    #[ensures(Self::p(!self))]
    fn g(&mut self);

    #[predicate]
    fn p(self) -> bool;
}

#[requires(T::p(*x) && n > 0)]
#[ensures(T::p(!x))]
fn repeat<T: A>(x: &mut T, n: u64) {
    let b = x;
    let mut i = 0;
    while i < n {
        thrust_macros::invariant!(|b: &mut T, x: FnParam<&mut T>| T::p(*b) && !b == !x.at_entry());
        b.f();
        i += 1;
    }
}

#[derive(PartialEq)]
struct X(i64);

impl Model for X {
    type Ty = X;
}

impl A for X {
    fn f(&mut self) {
        self.0 += 1
    }

    fn g(&mut self) {
        if !(self.0 > 0) { self.0 = 1 - self.0 }
    }

    #[predicate]
    fn p(self) -> bool {
        self.0 > 0
    }
}

#[derive(PartialEq)]
struct Y(i64);

impl Model for Y {
    type Ty = Y;
}

impl A for Y {
    fn f(&mut self) {
        self.0 += 1
    }

    fn g(&mut self) {
        if !(self.0 > 0) { self.0 = 1 - self.0 }
    }

    #[predicate]
    fn p(self) -> bool {
        self.0 > 0
    }
}

#[requires(true)]
#[ensures(X::p(result.0) && Y::p(result.1))]
fn target() -> (X, Y) {
    let (mut x, mut y) = (X(1), Y(-1));
    repeat(&mut x, 3);
    repeat(&mut y, 5);
    (x, y)
}

fn main() {}
