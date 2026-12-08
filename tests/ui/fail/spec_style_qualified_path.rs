//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -Aunused
// `thrust::qualified_path` reports a module-qualified path written three times in one module's
// specifications. The postcondition of `one` is broken.
#![warn(thrust::qualified_path)]

pub mod defs {
    #[thrust_macros::predicate]
    pub fn positive(x: i64) -> bool {
        x > 0
    }
}

#[thrust_macros::requires(crate::defs::positive(x))] //~ WARN: `crate::defs::positive` is written 3 times
#[thrust_macros::ensures(crate::defs::positive(result - 1))]
fn one(x: i64) -> i64 {
    x
}

#[thrust_macros::requires(crate::defs::positive(x))]
fn two(x: i64) {}

fn main() {}
