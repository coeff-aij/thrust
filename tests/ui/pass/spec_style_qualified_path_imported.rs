//@check-pass
//@compile-flags: -Adead_code -Aunused
// `thrust::qualified_path` leaves the names a `use` imports, of formulas and of annotation
// macros, and the qualified paths of the injected `std.rs`.
#![deny(thrust::qualified_path)]

use thrust_macros::{ensures, predicate, proof_assert, requires};

pub mod defs {
    use thrust_macros::predicate;

    #[predicate]
    pub fn positive(x: i64) -> bool {
        x > 0
    }
}

use defs::positive;

#[requires(positive(x))]
#[ensures(positive(result))]
fn one(x: i64) -> i64 {
    proof_assert!(|x: i64| positive(x));
    x
}

fn main() {}
