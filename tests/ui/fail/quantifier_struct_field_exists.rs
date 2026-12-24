//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_CHECK_OVERFLOW=conversions THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A checked `exists` over a struct needs a value of the struct: no `u64` field is negative.
use thrust_macros::ensures;
use thrust_models::exists;

#[derive(Clone, Copy)]
struct Size {
    raw: u64,
}

#[derive(Clone, Copy)]
struct Layout {
    size: Size,
    pow2: u64,
}

#[ensures(exists(|x: Layout| x.size.raw + 1 == 0))]
fn weights() {}

fn main() {}
