//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_macros::{ensures, requires};
use thrust_models::Model;
// The contract of `sides` is written at every `T: Shape`, so it is found at the type parameter
// by the call and by `post!`, and both name the same contract.
trait Shape: Model {
    fn sides(&self) -> u32 {
        3
    }
}

struct Sq;

impl Model for Sq {
    type Ty = ();
}

impl Shape for Sq {}

#[thrust::extern_spec_fn]
#[requires(true)]
#[ensures(result == 3)]
fn _extern_spec_sides<T: Shape + Model>(s: &T) -> u32 {
    <T as Shape>::sides(s)
}

#[ensures(thrust_macros::post!(<T as Shape>::sides(s), result + 1))]
fn f<T: Shape + Model>(s: &T) -> u32 {
    s.sides()
}

fn main() {
    let _ = f(&Sq);
}
