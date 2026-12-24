//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

// A `char` literal in a specification is its code point: `'A'` is 65, below `'a'`.

use thrust_macros::requires;
#[requires(c >= 'a')]
fn lower(c: char) -> u32 {
    c as u32
}

fn main() {
    lower('A');
}
