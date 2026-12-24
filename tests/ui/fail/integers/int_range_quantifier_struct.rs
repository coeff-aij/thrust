//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_CHECK_OVERFLOW=conversions THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `pass/integers/int_range_quantifier_struct.rs`: no payload of an `Option<u8>` is
// above `255`.
use thrust_macros::ensures;
use thrust_models::exists;

#[ensures(exists(|o: Option<u8>| match o {
    Some(n) => n >= 255 && n != 255,
    None => false,
}))]
fn ranges() {}

fn main() {}
