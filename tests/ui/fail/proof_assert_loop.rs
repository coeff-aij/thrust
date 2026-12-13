//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

// An intermediate fact in a loop body, checked there and assumed for the rest of the body.
use thrust_macros::{ensures, invariant, proof_assert, requires};
#[requires(n >= 0)]
#[ensures(result == 2 * n)]
fn double(n: i64) -> i64 {
    let mut i = 0;
    let mut s = 0;
    while i < n {
        invariant!(|i: i64, s: i64, n: i64| s == 2 * i && i <= n);
        s += 1;
        proof_assert!(|i: i64, s: i64| s == 2 * i + 2);
        s += 1;
        i += 1;
    }
    s
}

fn main() {
    assert!(double(3) == 6);
}
