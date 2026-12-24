//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_CHECK_OVERFLOW=conversions THRUST_SOLVER=tests/thrust-pcsat-wrapper

// An integer a `match` takes out of an enum is in its type's range: `e` is a `usize`, so the
// quantifier over `UIntN<64>` in `pick`'s postcondition applies to it.
use thrust_macros::{ensures, requires};
use thrust_models::forall;
use thrust_models::model::UIntN;

#[thrust::trusted]
#[requires(true)]
#[ensures(forall(|i: UIntN<64>| result == Some(i) ==> i < 10))]
fn pick() -> Option<usize> {
    unimplemented!()
}

fn main() {
    match pick() {
        Some(e) => assert!(e < 10),
        None => {}
    }
}
