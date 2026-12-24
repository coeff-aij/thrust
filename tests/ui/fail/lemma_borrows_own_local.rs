//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables

// The drop of a `&mut` that a lemma's body borrows gives the value the body left there, no other.
use thrust_macros::{ensures, lemma, requires};

#[lemma]
#[requires(true)]
#[ensures(result == x + 1)]
fn borrowed(x: i64) -> i64 {
    let mut a = x;
    let p = &mut a;
    *p += 1;
    a
}

#[lemma]
#[requires(true)]
#[ensures(result == x + 1)]
fn moved(x: i64) -> i64 {
    let mut a = x;
    let p = &mut a;
    let q = p;
    *q += 1;
    a
}

#[lemma]
#[requires(true)]
#[ensures(result == x + y)]
fn chosen(x: i64, y: i64) -> i64 {
    let mut a = x;
    let mut b = y;
    let p = if x < y { &mut a } else { &mut b };
    *p += 1;
    a + b
}

fn main() {}
