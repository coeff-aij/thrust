//@compile-flags: -C debug-assertions=off -A unused-variables -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// Rejected. `#[thrust_macros::predicate(derived)]` on an impl's item rather than the trait's.
use thrust_macros::{context, ensures, predicate};
use thrust_models::{forall, Model};
trait Iter {
    #[predicate(derived)]
    fn produces(self, item: isize) -> bool;
    #[ensures(forall(|i| result == Some(i) ==> Self::produces(*self, i)))]
    fn next(&mut self) -> Option<isize>;
}

#[derive(PartialEq)]
struct R { s: isize }
impl Model for R { type Ty = R; }

#[context]
impl Iter for R {
    #[predicate(derived)] //~ ERROR: `#[thrust_macros::predicate(derived)]` declares
    fn produces(self, item: isize) -> bool;

    fn next(&mut self) -> Option<isize> { Some(self.s) }
}

fn main() { let mut r = R { s: 0 }; let _ = r.next(); }
