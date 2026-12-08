//@check-pass
//@compile-flags: -Adead_code -Aunused
// `thrust::qualified_path` leaves a module-qualified path written twice in specifications and
// those written in code.
#![deny(thrust::qualified_path)]

pub mod defs {
    #[thrust_macros::predicate]
    pub fn positive(x: i64) -> bool {
        x > 0
    }

    pub fn id(x: i64) -> i64 {
        x
    }
}

#[thrust_macros::requires(crate::defs::positive(x))]
#[thrust_macros::ensures(crate::defs::positive(result))]
fn one(x: i64) -> i64 {
    crate::defs::id(crate::defs::id(crate::defs::id(x)))
}

fn main() {}
