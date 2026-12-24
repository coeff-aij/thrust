//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_CHECK_OVERFLOW=conversions THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A trusted `ensures` quantifying over a struct is assumed of the values of the struct only, so
// a statement true of every value assumes nothing false: `result` is `0`, not `1`.
use thrust_macros::ensures;
use thrust_models::forall;

#[derive(Clone, Copy)]
struct Size {
    raw: u64,
}

#[thrust::trusted]
#[ensures(result == 0 && forall(|x: Size| x.raw >= 0))]
fn zero() -> i64 {
    0
}

fn main() {
    let z = zero();
    assert!(z == 1);
}
