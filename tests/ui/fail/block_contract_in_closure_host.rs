//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
// A block whose host is a closure is read as the call of its copy there too: the code after it
// knows only its `ensures`.
use thrust_macros::block_contract;
fn main() {
    let f = |n: i64| -> i64 {
        let r = block_contract!(
            |n: i64| -> i64
            ensures(0 <= result),
            {
                if n > 0 {
                    0
                } else {
                    0
                }
            }
        );
        r + 1
    };
    assert!(f(1) == 1);
}
