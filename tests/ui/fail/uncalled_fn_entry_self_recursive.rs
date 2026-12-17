//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
// A function that only calls itself is named by no other code of the crate, so it is checked for
// every argument: `n` may be 100 or more.

fn count_down(n: u32) -> u32 {
    assert!(n < 100);
    if n == 0 { 0 } else { count_down(n - 1) }
}

fn main() {}
