//@compile-flags: -C debug-assertions=off -A unused-variables
//@no-rustfix
// The error is at the statement, not at the `=` of the `let` as a wrong equality.
use thrust_macros::ensures;

#[ensures({
    let next = x + 1; //~ ERROR: a formula has no statements
    result == next
})]
fn succ(x: i64) -> i64 {
    x + 1
}

fn main() {
    succ(1);
}
