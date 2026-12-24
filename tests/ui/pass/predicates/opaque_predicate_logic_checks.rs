//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// The termination check of a logic function reads the definitions of its own module's opaque
// functions: `f` recurses only under `same(k) > 0`, which bounds the variant only by the definition of
// `same`. (`f` is opaque too: a transparent recursive definition that applies a universal
// function gets no answer from PCSat.)

use m::f;
use thrust_macros::{ensures, requires};
mod m {
    use thrust_macros::{logic, variant};
    #[logic]
    #[thrust::opaque]
    pub fn same(k: i64) -> i64 {
        k
    }

    #[variant(k)]
    #[logic]
    #[thrust::opaque]
    pub fn f(k: i64) -> i64 {
        if same(k) > 0 { f(k - 1) } else { 0 }
    }
}

#[requires(f(k) == 0)]
#[ensures(result == k)]
fn use_f(k: i64) -> i64 {
    k
}

fn main() {}
