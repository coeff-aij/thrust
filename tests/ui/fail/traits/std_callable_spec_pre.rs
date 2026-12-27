//@error-in-other-file: Unsat
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of the pass test: `pre!`, proved in `accepted` from std.rs's contract, would give
// `x == 1` in `main` if it read the spec of `i64`'s `hash` there.

use std::hash::{Hash, Hasher};
use thrust_macros::{ensures, pre, requires};
use thrust_models::Model;

struct Sum(u64);

impl Model for Sum {
    type Ty = Sum;
}

impl Hasher for Sum {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {}
}

#[thrust::extern_spec_fn]
#[requires(*x == 1)]
#[ensures(true)]
fn _extern_spec_i64_hash(x: &i64, state: &mut Sum) {
    <i64 as Hash>::hash(x, state)
}

#[requires(true)]
#[ensures(pre!(<T as Hash>::hash::<Sum>(x, state)))]
fn accepted<T: Hash + Model>(x: &T, state: &mut Sum) {}

fn main() {
    let mut state = Sum(0);
    let x = 5_i64;
    accepted(&x, &mut state);
    assert!(x == 1);
}
