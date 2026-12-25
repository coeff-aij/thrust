//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A lifetime that only the result names is a generic parameter of the function and not of its
// `requires`, whose parameters have no result.

#[thrust_macros::requires(n > 0)]
#[thrust_macros::ensures(result == None)]
fn none<'a, T>(x: T, n: i64) -> Option<&'a T> {
    assert!(n > 1);
    None
}

fn main() {
    assert!(none(true, 1).is_none());
}
