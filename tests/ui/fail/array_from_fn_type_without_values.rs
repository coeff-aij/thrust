//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=z3

// Two arrays over `Infallible` are equal in Rust, whatever their elements would be; the logic's have
// an element at `()`.
use std::convert::Infallible;
use thrust_models::model::{Array, Int};

#[thrust_macros::ensures(Array::<Infallible, Int>::from_fn(|i: Infallible| n) != Array::<Infallible, Int>::from_fn(|i: Infallible| n + 1))] //~ ERROR: a formula cannot bind
fn differ(n: i64) {}

fn main() {}
