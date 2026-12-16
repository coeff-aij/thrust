//@compile-flags: -Adead_code -Aunused
//@no-rustfix
// A `#[deny]` of a spec-style lint on a function reaches the formulas its contract generates
// next to it, and one on a predicate reaches its body.
#![allow(thrust::negated_implication)]

#[deny(thrust::negated_implication)]
#[thrust_macros::requires(!(x > 0) || x >= 1)] //~ ERROR: negated disjunct
fn denied(x: i64) {}

#[thrust_macros::predicate]
#[deny(thrust::negated_implication)]
fn positive_then(x: i64, y: i64) -> bool {
    !(x > 0) || y > 0 //~ ERROR: negated disjunct
}

// The companion of a lemma with a variant restates its contract; an `#[allow]` on the lemma
// reaches the formulas of both under a `#[deny]` of the module.
#[deny(thrust::negated_implication)]
mod strict {
    #[thrust_macros::lemma]
    #[thrust_macros::variant(n)]
    #[thrust_macros::requires(n >= 0)]
    #[thrust_macros::ensures(!(n > 0) || n >= 1)]
    #[allow(thrust::negated_implication)]
    fn descends(n: i64) {
        if n > 0 {
            descends(n - 1)
        }
    }
}

fn main() {}
