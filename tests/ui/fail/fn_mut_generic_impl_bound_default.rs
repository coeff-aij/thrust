//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_macros::{ensures, requires};
use thrust_models::{Model, model::Closure};
// `W`'s `apply` is `FnMut`-bounded through its impl's parameter and its trait contract cannot state `F`'s precondition or result, so the generic body is verified once over `F`
// without them, and Thrust refutes it: `apply` calls `F` at 1, and `dec`, the closure `caller2` gives, asserts `x > 0`. A specification that needs those facts must state them
// in the contract of a generic function (`pre!`, `post!`, `hist_inv!`); a trait contract cannot, and
// an instance is not analyzed again at the closure.
trait Ap {
    #[requires(true)]
    #[ensures(true)]
    fn apply(&mut self) -> i32;

    #[requires(true)]
    #[ensures(true)]
    fn twice(&mut self) -> i32 {
        self.apply()
    }
}

struct W<F> {
    f: F,
}

impl<F> Model for W<F> {
    type Ty = W<Closure<F>>;
}

impl<F: FnMut(i32) -> i32> Ap for W<F> {
    fn apply(&mut self) -> i32 {
        (self.f)(1)
    }
}

#[thrust::callable]
fn gen<T: Ap>(t: &mut T) -> i32 {
    t.apply()
}

fn dec(x: i32) -> i32 {
    assert!(x > 0);
    x + 1
}

#[thrust::callable]
fn caller2() {
    let mut w = W { f: dec };
    w.twice();
}

#[thrust::callable]
fn conc() {
    let mut n = 0;
    let mut w = W {
        f: |x| {
            n += 1;
            x + 1
        },
    };
    w.apply();
}

fn main() {}
