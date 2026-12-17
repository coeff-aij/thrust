//@check-pass
//@compile-flags: -C debug-assertions=off
// A closure defined and called in a block's body.
use thrust_macros::block_contract;
fn main() {
    let n = 5i64;
    let r = block_contract!(
        |n: i64| -> i64
        requires(0 < n && n < 100),
        ensures(result == n + 1),
        {
            let add = |m: i64| m + 1;
            add(n)
        }
    );
    assert!(r == 6);
}
