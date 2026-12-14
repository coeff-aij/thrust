//@compile-flags: -C debug-assertions=off -A unused-variables
use thrust_macros::{ensures, requires};
use thrust_models::Model;
// A model may not hold a `&str`, in an enum either.
#[derive(Clone, Copy)]
enum E { A(&'static str), B }
impl Model for E { type Ty = E; } //~ ERROR: the model `E` holds `str`
#[thrust::trusted]
#[requires(true)]
#[ensures(result != a)]
fn flip(a: E) -> E { match a { E::A("x") => E::A("y"), _ => E::A("x") } }
fn main() { let _ = flip(E::A("x")); assert!(1 == 2); }
