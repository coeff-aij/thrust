//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables

// rustc reads the field of `Ok` without a test where `Err` has no values. A lemma's contract is
// assumed of every value of the sort, which has `Err(())`, so the variant has to be given.
use std::convert::Infallible;

#[thrust_macros::lemma]
#[thrust_macros::requires(match r { Ok(_) => true, Err(_) => false })]
#[thrust_macros::ensures(match r { Ok(_) => true, Err(_) => false })]
fn is_ok(r: Result<i64, Infallible>) {
    let Ok(n) = r;
}

#[thrust_macros::lemma]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(match r { Ok(n) => result == n, Err(n) => result == n })]
fn payload(r: Result<i64, i64>) -> i64 {
    match r {
        Ok(n) => n,
        Err(n) => n,
    }
}

fn main() {}
