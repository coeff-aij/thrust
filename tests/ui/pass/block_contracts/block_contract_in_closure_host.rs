//@check-pass
//@compile-flags: -C debug-assertions=off
// A block whose host is a closure is read as the call of its copy there too.
fn main() {
    let f = |n: i64| -> i64 {
        let r =
            #[thrust_macros::ensures(result == 0)]
            thrust_macros::block_contract!(|n: i64| -> i64 {
                if n > 0 {
                    0
                } else {
                    0
                }
            });
        r + 1
    };
    assert!(f(1) == 1);
}
