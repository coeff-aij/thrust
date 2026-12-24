//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
// A block whose host is a closure is read as the call of its copy there too: the code after it
// knows only its `ensures`.
fn main() {
    let f = |n: i64| -> i64 {
        let r =
            #[thrust_macros::ensures(0 <= result)]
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
