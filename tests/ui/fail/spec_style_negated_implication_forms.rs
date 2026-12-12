//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -Aunused
//@no-rustfix
// `thrust::negated_implication` reads a negated disjunction as a premise
// (`!(a || b) || c` is `(a || b) ==> c`), a conclusion that holds `==` or is a disjunction in
// parentheses, and suggests no parentheses a call or a closure body does not need: `==>` in a
// formula macro, `implies(a, b)` in a predicate or logic body. The postcondition of `contract`
// is broken.
#![warn(thrust::negated_implication)]

#[thrust_macros::predicate]
fn either_then(x: i64, y: i64) -> bool {
    !(x > 0 || y > 0) || x + y > 0 //~ WARN: negated disjunct
    //~^ HELP: write `implies(x > 0 || y > 0, x + y > 0)` with `thrust_models::implies`
}

#[thrust_macros::logic]
fn pick(x: i64, y: i64) -> i64 {
    if !(x > 0) || (y == x || y > 0) { x } else { y } //~ WARN: negated disjunct
    //~^ HELP: write `implies(x > 0, y == x || y > 0)` with `thrust_models::implies`
}

#[thrust_macros::requires(!(x > 0 || y > 0) || x == y)] //~ WARN: negated disjunct
//~^ HELP: write `(x > 0 || y > 0) ==> x == y`
#[thrust_macros::requires(!(x > 1) || (x > 3 || y > 3))] //~ WARN: negated disjunct
//~^ HELP: write `x > 1 ==> (x > 3 || y > 3)`
#[thrust_macros::requires(thrust_models::forall(|z: i64| (!(z > 0) || z + x > -5)))] //~ WARN: negated disjunct
//~^ HELP: write `z > 0 ==> z + x > -5`
#[thrust_macros::ensures(result == 1)]
fn contract(x: i64, y: i64) -> i64 {
    thrust_macros::proof_assert!(|x: i64, y: i64| !(x > 9 || y > 9) || x + y > 9 || x == 2); //~ WARN: negated disjunct
    //~^ HELP: write `(x > 9 || y > 9) ==> x + y > 9 || x == 2`
    0
}

#[thrust_macros::logic]
fn g(a: bool, b: bool) -> bool {
    a && b
}

#[thrust_macros::requires(g(!(x > 0) || x >= 1, true))] //~ WARN: negated disjunct
//~^ HELP: write `x > 0 ==> x >= 1`
#[thrust_macros::requires(!(x > 0) || (!(y > 0) || x >= 1))] //~ WARN: negated disjunct
//~^ HELP: write `x > 0 ==> (!(y > 0) || x >= 1)`
#[thrust_macros::ensures(result == 1)]
fn call_argument_and_nested(x: i64, y: i64) -> i64 {
    0
}

fn main() {}
