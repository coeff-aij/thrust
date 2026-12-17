//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// A block in a loop: the loop goes back to the branch of the block, which is not an exit of the
// block.
use thrust_macros::{block_contract, ensures, requires};

#[requires(0 <= n)]
#[ensures(result == n)]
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
