//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A verified function that unwraps a `Result` with an error of `&S` can run `S`'s ignored
// `Debug::fmt`, which `unwrap` prints on its way to a panic.
use thrust_macros::{ensures, requires};
use thrust_models::Model;
pub struct S(i32);

impl Model for S {
    type Ty = Self;
}

impl std::fmt::Debug for S {
    #[thrust::ignored]
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { //~ ERROR: a verified function can run it
        write!(f, "S")
    }
}

#[requires(true)]
#[ensures(true)]
pub fn show(s: &S) -> usize {
    let r: Result<usize, &S> = Ok(s.0 as usize);
    r.unwrap()
}
