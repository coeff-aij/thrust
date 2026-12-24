//@check-pass
//@compile-flags: -C debug-assertions=off -A unused-variables -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The impl of `Tr<bool>` concludes `p`, derived at `Tr<isize>` for the same type. Accepted, as
// `derived_client_requires`.
use thrust_macros::{context, ensures, predicate, requires};
use thrust_models::Model;
trait Tr<X> {
    #[predicate(derived)]
    fn p(self, x: X) -> bool;

    #[ensures(Self::p(*self, x))]
    fn step(&self, x: X);
}

#[derive(PartialEq, Clone, Copy)]
struct S {
    a: isize,
}

impl Model for S {
    type Ty = S;
}

#[context]
impl Tr<isize> for S {
    fn step(&self, x: isize) {}
}

#[context]
impl Tr<bool> for S {
    fn step(&self, x: bool) {
        need(*self, 42);
    }
}

#[requires(<S as Tr<isize>>::p(s, x))]
fn need(s: S, x: isize) {}

fn main() {}
