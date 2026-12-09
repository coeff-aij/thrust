//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_INT_RANGE=conversions THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A variable a quantifier binds at a struct ranges over the values of the struct, so its
// unsigned fields, also those of a nested struct, are in range with `THRUST_INT_RANGE`, as a
// parameter's are: a checked `forall` may use them, and a checked `exists` needs a witness
// that has them.
use thrust_models::{exists, forall};

#[derive(Clone, Copy)]
struct Size {
    raw: u64,
}

#[derive(Clone, Copy)]
struct Layout {
    size: Size,
    pow2: u64,
}

#[thrust_macros::ensures(forall(|x: Layout| 2 * x.pow2 + x.size.raw >= 0))]
#[thrust_macros::ensures(exists(|x: Layout| x.pow2 == 0 && x.size.raw == 5))]
fn weights() {}

#[thrust::trusted]
#[thrust_macros::ensures(result == 0 && forall(|x: Layout| x.size.raw >= 0))]
fn zero() -> i64 {
    0
}

fn main() {
    let z = zero();
    assert!(z == 0);
}
