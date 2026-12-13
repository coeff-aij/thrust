//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -Adead_code -Aunused
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_macros::predicate;
use thrust_models::Model;
// A generic caller at `T := Even` calls an impl method that assumes the invariant, with an odd
// value.
#[derive(Clone, Copy)]
struct Even(i64);
impl Model for Even { type Ty = Self; }
impl Invariant for Even {
    #[predicate]
    fn invariant(self) -> bool {
        self.0 % 2 == 0
    }
}
trait Tr { fn m(self); }
impl Tr for Even { fn m(self) { assert!(self.0 % 2 == 0); } }
fn h<T: Tr>(t: T) { t.m() }
fn main() { h(Even(1)); }
