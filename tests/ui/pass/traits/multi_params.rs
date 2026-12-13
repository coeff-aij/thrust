//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

use thrust_macros::{ensures, requires};
trait A {
    #[requires(Self::p(*self))]
    #[ensures(Self::p(!self))]
    fn f(&mut self);
    #[requires(true)]
    #[ensures(Self::p(!self))]
    fn g(&mut self);

    #[thrust_macros::predicate]
    fn p(self) -> bool;
}

#[requires(T::p(*x) && n > 0)]
#[ensures(T::p(!x) && S::p(!y))]
fn multi_loop<'a, T: A, S: A>(x: &mut T, y: &mut S, n: u64) {
    let mut i = 0;
    while i < n { // The loop depends on P
        x.f(); i += 1;
    }

    let mut j = 0;
    while j < n { // The loop depends on Q
        y.g(); j += 1;
    }
}

fn main() {}
