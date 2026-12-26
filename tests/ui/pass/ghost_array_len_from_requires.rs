//@check-pass
//@compile-flags: -Adead_code -Aunused_variables -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// What the function requires of a const parameter is known of the arrays of that length.

use thrust_macros::{ensures, requires};
use thrust_models::{model::Seq, Ghost};

#[requires(N == 2)]
#[ensures(true)]
fn pair<const N: usize>(z: i64) {
    let array: Ghost<[i64; N]> = thrust_macros::ghost!(|z: i64| -> [i64; N] {
        Seq::singleton(z).concat(Seq::singleton(z))
    });
}

#[requires(N == M)]
#[ensures(true)]
fn same_len<const N: usize, const M: usize>(a: [i64; N]) {
    let array: Ghost<[i64; M]> = thrust_macros::ghost!(|a: [i64; N]| -> [i64; M] { a });
}

fn main() {}
