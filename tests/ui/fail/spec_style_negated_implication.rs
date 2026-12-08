//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -Aunused
//@no-rustfix
// `thrust::negated_implication` asks for `a ==> b` where a specification writes `!a || b`,
// with the parentheses the place needs. The postcondition of `contract` is broken.
#![warn(thrust::negated_implication)]

#[thrust_macros::predicate]
fn positive_then(x: i64, y: i64) -> bool {
    !(x > 0) || y > 0 //~ WARN: negated disjunct
    //~^ HELP: write `implies(x > 0, y > 0)` with `thrust_models::implies`
}

#[thrust_macros::requires(!(x > 0 && y > 0) || x + y > 0)] //~ WARN: negated disjunct
//~^ HELP: write `x > 0 && y > 0 ==> x + y > 0`
#[thrust_macros::requires(x >= 0 && (!(x > 1) || !(y > 1) || x + y > 2))] //~ WARN: negated disjunct
//~^ HELP: write `(x > 1 && y > 1 ==> x + y > 2)`
#[thrust_macros::requires(!(x > 2) || y > 2 ==> x + y > 4)] //~ WARN: negated disjunct
//~^ HELP: write `(x > 2 ==> y > 2)`
#[thrust_macros::ensures(result == 1)]
fn contract(x: i64, y: i64) -> i64 {
    0
}

fn invariant(n: i64) {
    let mut i = 0;
    while i < n {
        thrust_macros::invariant!(|i: i64, n: i64| !(i > 0) || i <= n || n < 0); //~ WARN: negated disjunct
        //~^ HELP: write `i > 0 ==> i <= n || n < 0`
        i += 1;
    }
}

fn main() {}
