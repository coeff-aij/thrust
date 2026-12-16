//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The loop visits each element of the slice exactly once, so it counts the length and not one
// more than the length. A slice of length 0 already refutes the claim.

use core::slice::Iter;
use thrust_macros::{ensures, requires};
#[requires((*s).len() >= 0)]
#[ensures(result == (*s).len() + 1)]
fn count<T>(s: &[T]) -> usize
{
    let mut it = s.iter();
    let mut n = 0;
    while let Some(_x) = it.next() {
        thrust_macros::invariant!(|it: Iter<'_, T>, n: usize, s: &[T]|
            it.0 == *s && n == it.1 && it.1 <= it.0.len());
        n = n + 1;
    }
    assert!(n == s.len() + 1);
    n
}

fn main() {}
