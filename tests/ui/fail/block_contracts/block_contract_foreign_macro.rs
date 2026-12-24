//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// Another macro named `block_contract` in a block: rustc resolves it in the copy and in place, so
// it expands the same way in both, here to 7, and the block is not 1.
use thrust_macros::block_contract;
mod other {
    macro_rules! block_contract {
        ($($t:tt)*) => {
            7i64
        };
    }
    pub(crate) use block_contract;
}
fn main() {
    let r = block_contract!(|| -> i64 ensures(result == 7), {
        other::block_contract!(|| -> i64 ensures(result == 1), { 1 })
    });
    assert!(r == 1);
}
