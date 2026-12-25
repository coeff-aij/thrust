//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A `&mut` argument the program never uses, kept only by a ghost after a call: it is still
// resolved at entry, as before the ghost read, and carried to the read as a block parameter, so
// its final value is the current `5`, not `6`.
use thrust_macros::{ensures, ghost, requires};
use thrust_models::Ghost;

#[requires(!g == n)]
#[ensures(true)]
fn is(g: Ghost<&mut i64>, n: i64) {}

#[requires(true)]
#[ensures(result == x)]
fn id(x: i64) -> i64 {
    x
}

#[requires(*r == 5)]
#[ensures(!r == 5)]
fn unused(r: &mut i64) {
    let z = id(0);
    let g = ghost!(|r: &mut i64| -> &mut i64 { r });
    is(g, 6);
}

fn main() {
    let mut a = 5;
    unused(&mut a);
}
