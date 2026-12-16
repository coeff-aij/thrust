//@error-in-other-file: spec bound not satisfied
//@compile-flags: -C debug-assertions=off

// Rejected, not Unsat. `same` is verified generically under `T: ModelEq`, which Thrust assumes of
// `T`; the instance at `&mut i64`, whose `==` does not read the final value its model has, fails it.
use thrust_macros::{ensures, requires};
use thrust_models::Model;

#[requires(true)]
#[ensures(true)]
fn same<T: PartialEq + Model>(a: Option<T>, b: Option<T>) -> bool {
    a == b
}

fn main() {
    let mut x = 1i64;
    let mut y = 1i64;
    let _ = same(Some(&mut x), Some(&mut y));
}
