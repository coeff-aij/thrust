//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -A unused-variables -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_macros::{ensures, requires};
use thrust_models::Model;
// The spec of `sides` is written at `Sq` alone, so at the type parameter `T` the method is
// unspecified, as one without a contract is: a call, `pre!` and `post!` all take the unspecified
// type and none reports a missing contract.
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
fn _extern_spec_sides_sq(s: &Sq) -> u32 {
    <Sq as Shape>::sides(s)
}

#[ensures(thrust_macros::post!(<T as Shape>::sides(s), result))]
fn by_post<T: Shape + Model>(s: &T) -> u32 {
    s.sides()
}

#[requires(thrust_macros::pre!(<T as Shape>::sides(s)))]
fn by_pre<T: Shape + Model>(s: &T) -> u32 {
    s.sides()
}

#[ensures(result == 3)]
fn by_call<T: Shape + Model>(s: &T) -> u32 {
    s.sides()
}

fn main() {
    let _ = by_post(&Sq);
    let _ = by_pre(&Sq);
    let r = by_call(&Sq);
    let _ = r;
}
