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

struct Bound;

impl Bound {
    #[thrust_macros::predicate]
    fn within<T>(n: i64, m: i64) -> bool {
        n <= m
    }

    // A call of an associated predicate has no written span, so the parent `&&` cannot be
    // matched to its source; the author's parentheses around the implication stay.
    fn invariant_chain(n: i64, i: &mut i64) {
        while *i < n {
            thrust_macros::invariant!(|i: &mut i64, n: i64|
                n >= 0
                && Self::within::<i64>(n, n)
                && (!(!i > 0 && n > 3) || !i <= n) //~ WARN: negated disjunct
                && !i <= n + 1);
            //~^^ HELP: write `(!i > 0 && n > 3 ==> !i <= n)`
            *i += 1;
        }
    }
}

fn main() {}
