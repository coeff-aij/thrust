//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -C opt-level=3
//@rustc-env: THRUST_OPTIMIZED_MIR=1
// Under the optimized MIR the branch of a block stays a call of its marker and a switch on it,
// so the block is read as the call of its copy: the code after it knows what `ensures` says.
use thrust_macros::block_contract;
fn main() {
    let x = 3i64;
    let mut y = 0i64;
    let r = block_contract!(
        |x: i64, mut y: i64| -> i64
        requires(0 <= x && x < 100),
        ensures(y == x && result == x + 1),
        {
            y = x;
            x + 1
        }
    );
    assert!(r == 5);
}
