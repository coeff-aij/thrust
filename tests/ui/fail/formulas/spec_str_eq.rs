//@compile-flags: -C debug-assertions=off -A unused-variables

// A `&str` has no model: a specification sees the parameters as `NoModel`, which it may not
// compare, since `a == b` would hold of any two strings.
use thrust_macros::{ensures, requires};
#[thrust::trusted]
#[requires(a == b)] //~ ERROR: cannot compare values of `thrust_models::model::NoModel`
#[ensures(true)]
fn t(a: &str, b: &str) {}

fn main() {
    t("x", "y");
}
