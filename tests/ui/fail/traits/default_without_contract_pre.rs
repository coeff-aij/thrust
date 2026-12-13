//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -A unused-variables -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_macros::{ensures, requires};
use thrust_models::Model;
// `pre!` of `sides` at `T` holds over the type parameter, as `sides` has no contract; `f` is
// verified assuming that every impl accepts any arguments, which is checked of `Sq` at `main`.
// The default body, which `Sq` overrides, is not `Sq`'s.
trait Shape {
    fn sides(&self, n: u32) -> u32 {
        assert!(n > 0);
        3
    }
}

struct Sq;

impl Model for Sq {
    type Ty = ();
}

impl Shape for Sq {
    fn sides(&self, n: u32) -> u32 {
        assert!(n > 0);
        2
    }
}

#[requires(true)]
#[ensures(thrust_macros::pre!(<T as Shape>::sides(s, n)))]
fn f<T: Shape>(s: &T, n: u32) {}

fn main() {
    f(&Sq, 0);
}
