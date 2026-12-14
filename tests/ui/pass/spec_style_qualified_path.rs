//@check-pass
//@compile-flags: -Adead_code -Aunused
// `thrust::qualified_path` leaves the paths written in code, and the specifications that name
// what they use by an import.
#![deny(thrust::qualified_path)]

pub mod defs {
    use thrust_macros::predicate;

    #[predicate]
    pub fn positive(x: i64) -> bool {
        x > 0
    }

    pub fn id(x: i64) -> i64 {
        x
    }
}

use defs::positive;
use thrust_macros::{ensures, requires};

#[requires(positive(x))]
#[ensures(positive(result))]
fn one(x: i64) -> i64 {
    // A qualified path in code, not in a specification, is out of the lint's scope.
    crate::defs::id(crate::defs::id(crate::defs::id(x)))
}

fn main() {}
