//@check-pass
//@compile-flags: -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_CHECK_OVERFLOW=conversions THRUST_SOLVER=tests/thrust-pcsat-wrapper

// Logic functions whose results have facts in a tuple, a generic enum at an instance and a `&mut`:
// within their parameters' range their value is the body's.
use thrust_macros::{ensures, logic, requires};
use thrust_models::model::{Mut, UIntN};
use thrust_models::Model;

#[derive(PartialEq)]
pub enum R<A> {
    Ok(A),
    Err(A),
}

impl<A> Model for R<A> {
    type Ty = Self;
}

#[logic]
fn r(n: usize) -> R<UIntN<64>> {
    R::Ok(n)
}

#[logic]
fn t(n: usize) -> (UIntN<64>, bool) {
    (n, true)
}

#[logic]
fn m(n: usize) -> Mut<UIntN<64>> {
    Mut::new(n, n)
}

#[requires(true)]
#[ensures(r(n) == R::Ok(n) && t(n) == (n, true) && m(n) == Mut::new(n, n))]
fn f(n: usize) {}

fn main() {}
