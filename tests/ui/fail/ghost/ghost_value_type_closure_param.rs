//@compile-flags: -C debug-assertions=off
// A value whose type is a closure type parameter has the model of a closure as the term's type,
// not the model of the parameter, which the inferred type would give: write the type instead.

use thrust_macros::context;
use thrust_models::Ghost;

fn expect_closure<F: Fn(i64) -> i64>(g: Ghost<F>) {
    let _ = g;
}

// Under `#[thrust_macros::context]` the error is reported at the attribute, not at the `ghost!`.
#[context] //~ ERROR: this `ghost!` has no written value type
fn apply<F: Fn(i64) -> i64>(f: F) {
    expect_closure::<F>(thrust_macros::ghost!(|f: &F| *f));
}

fn main() {}
