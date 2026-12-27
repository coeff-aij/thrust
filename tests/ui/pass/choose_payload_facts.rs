//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A chosen value has the facts of its type, also of an enum's payload: here `n >= 0` gives it.

use thrust_macros::{choose, ensures, proof_assert, requires};
use thrust_models::{exists, Ghost};

#[requires(n >= 0)]
#[ensures(true)]
fn some_of(n: i64) {
    let r = choose!(|n: i64| -> Option<usize> {
        exists(|r: Option<usize>| match r { Some(k) => k == n, None => false })
    });
    proof_assert!(|n: i64, r: Ghost<Option<usize>>| match r { Some(k) => k == n, None => false });
}

fn main() {
    some_of(3);
}
