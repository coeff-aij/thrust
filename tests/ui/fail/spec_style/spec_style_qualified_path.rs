//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -Aunused
// `thrust::qualified_path` reports, by default, every module-qualified path written in a module's
// specifications, the paths of the annotation macros included, once per module and path. The
// postcondition of `one` is broken.
#![warn(thrust::qualified_path)]

pub mod defs {
    #[thrust_macros::predicate] //~ WARN: `thrust_macros::predicate` is written once
    pub fn positive(x: i64) -> bool {
        x > 0
    }
}

#[thrust_macros::requires(crate::defs::positive(x))] //~ WARN: `crate::defs::positive` is written 3 times
//~^ WARN: `thrust_macros::requires` is written 2 times
#[thrust_macros::ensures(crate::defs::positive(result - 1))] //~ WARN: `thrust_macros::ensures` is written once
fn one(x: i64) -> i64 {
    x
}

#[thrust_macros::requires(crate::defs::positive(x))]
fn two(x: i64) {
    thrust_macros::proof_assert!(|x: i64| x == x); //~ WARN: `thrust_macros::proof_assert` is written once
}

fn main() {}
