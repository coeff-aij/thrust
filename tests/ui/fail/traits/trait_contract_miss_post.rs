//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=true
use thrust_macros::{ensures, requires};
use thrust_models::Model;
// The contract of `sides` is written at `Sq` alone, so it is not found at the type parameter `T`:
// the call, `pre!` and `post!` each report that instead of taking the unspecified type.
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

#[ensures(thrust_macros::post!(<T as Shape>::sides(s), result))] //~ ERROR: whose contract was not found
fn f<T: Shape + Model>(s: &T) -> u32 {
    let _ = s;
    3
}

fn main() {
    let _ = f(&Sq);
}
