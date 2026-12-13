//@compile-flags: -C debug-assertions=off
// A value without a model (`&str`) is rejected: its term is `NoModel`, not the value's model.

use thrust_models::Ghost;

fn expect_str(g: Ghost<&str>) {
    let _ = g;
}

fn f(s: &str) {
    expect_str(thrust_macros::ghost!(|s: &str| s)); //~ ERROR: the term of this `ghost!` has the model type
}

fn main() {}
