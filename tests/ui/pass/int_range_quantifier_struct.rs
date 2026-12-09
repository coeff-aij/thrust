//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_INT_RANGE=conversions THRUST_SOLVER=tests/thrust-pcsat-wrapper

// With `THRUST_INT_RANGE`, a variable a quantifier binds at a struct or an enum ranges over the
// values of its type: its fields and payloads have the ranges of their integer types, and an
// `exists` over an enum has a witness whose payload has them.
use thrust_models::{exists, forall};

#[derive(Clone, Copy)]
struct Pair {
    a: u8,
    b: i8,
}

#[thrust_macros::ensures(forall(|x: Pair| x.a <= 255 && -128 <= x.b && x.b <= 127))]
#[thrust_macros::ensures(forall(|o: Option<u8>| match o {
    Some(n) => n <= 255,
    None => true,
}))]
#[thrust_macros::ensures(exists(|o: Option<u8>| o == Some(255)))]
fn ranges() {}

fn main() {}
