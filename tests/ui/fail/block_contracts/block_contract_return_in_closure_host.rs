//@compile-flags: -C debug-assertions=off
// A `return` out of a block whose host is a closure leaves the closure in place, but only the
// copy in the call.
fn main() {
    let f = |n: i64| -> i64 {
        let r =
            #[thrust_macros::ensures(result == 0)]
            thrust_macros::block_contract!(|n: i64| -> i64 {
                if n > 0 {
                    return 0; //~ ERROR: a path of a `block_contract!` block returns from the function the block is written in
                }
                0
            });
        r + 1
    };
    assert!(f(1) == 1);
}
