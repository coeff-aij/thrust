//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -Aunused
// `thrust::repeated_formula` counts the tokens of a formula as its threshold does, one per
// token of the lexer: the character literal `' '` is one token. The longest formula written
// three times is the body, braces included. The postcondition of `broken` is broken.
#![warn(thrust::repeated_formula)]

#[thrust_macros::predicate]
fn one(first: i64, length: i64, c: char, d: char, e: char, f: bool) -> bool { //~ WARN: this formula of 32 tokens is written 3 times
    0 <= first && first < length && c != ' ' && d != ' ' && e != ' ' && f
}

#[thrust_macros::predicate]
fn two(first: i64, length: i64, c: char, d: char, e: char, f: bool) -> bool {
    0 <= first && first < length && c != ' ' && d != ' ' && e != ' ' && f
}

#[thrust_macros::predicate]
fn three(first: i64, length: i64, c: char, d: char, e: char, f: bool) -> bool {
    0 <= first && first < length && c != ' ' && d != ' ' && e != ' ' && f
}

#[thrust_macros::ensures(result == 1)]
fn broken() -> i64 {
    0
}

fn main() {}
