//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_macros::{ensures, predicate, requires};
use thrust_models::Model;
// `post!` of `sides` at `T` in a predicate body names the predicate every impl's result satisfies,
// as one written in the `ensures` does (`default_without_contract_post.rs`).
trait Shape {
    fn sides(&self) -> u32 {
        3
    }
}

struct Sq;

impl Model for Sq {
    type Ty = ();
}

impl Shape for Sq {
    fn sides(&self) -> u32 {
        2
    }
}

#[predicate]
fn sides_of<T: Shape>(s: &T, n: u32) -> bool {
    thrust_macros::post!(<T as Shape>::sides(s), n)
}

#[requires(true)]
#[ensures(sides_of::<T>(s, result))]
fn f<T: Shape>(s: &T) -> u32 {
    3
}

fn main() {
    let r = f(&Sq);
    assert!(r == 2);
}
