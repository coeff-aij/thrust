//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables -A unreachable-code

// rustc gives a call no return block where its result type has no values. In a lemma such a call
// must be unreachable in the logic, as one of a lemma that returns `!` under a false premise is.
use std::convert::Infallible;
use thrust_macros::{ensures, lemma, requires, variant};

#[lemma]
#[requires(false)]
#[ensures(false)]
fn absurd(x: Infallible) -> ! {
    match x {}
}

#[lemma]
#[requires(match r { Ok(_) => true, Err(_) => false })]
#[ensures(match r { Ok(n) => result == n, Err(_) => false })]
fn payload(r: Result<i64, Infallible>) -> i64 {
    match r {
        Ok(n) => n,
        Err(e) => absurd(e),
    }
}

#[lemma]
#[requires(true)]
#[ensures(true)]
fn same(x: Infallible) -> Infallible {
    x
}

#[lemma]
#[requires(b)]
#[ensures(result == 1)]
fn unless_absurd(b: bool, x: Infallible) -> i64 {
    if !b {
        same(x);
    }
    1
}

#[lemma]
#[variant(n)]
#[requires(n >= 0 && false)]
#[ensures(false)]
fn absurd_rec(n: i64, x: Infallible) -> Infallible {
    if n > 0 {
        absurd_rec(n - 1, x)
    } else {
        x
    }
}

fn main() {}
