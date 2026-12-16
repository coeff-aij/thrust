//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
// A block in a loop, whose `ensures` is all the code after it knows: `result == n + 1` does not
// hold.
use thrust_macros::{block_contract, ensures, requires};

#[requires(0 <= n)]
#[ensures(result == n + 1)]
fn count(n: i64) -> i64 {
    let mut i = 0;
    let mut c = 0;
    while i < n {
        block_contract!(
            |mut c: i64| -> ()
            ensures(c == old!(c) + 1),
            { c += 1; }
        );
        i += 1;
    }
    c
}

fn main() {}
