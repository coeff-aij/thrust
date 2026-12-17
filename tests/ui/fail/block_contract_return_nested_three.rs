//@compile-flags: -C debug-assertions=off
// A `return` in the innermost of three nested blocks leaves each of them, and is reported once,
// at the `return`.
fn h(x: i64) -> i64 {
    let r =
        #[thrust_macros::ensures(result == 4)]
        thrust_macros::block_contract!(|x: i64| -> i64 {
        let y =
            #[thrust_macros::ensures(result == 3)]
            thrust_macros::block_contract!(|x: i64| -> i64 {
            let z =
                #[thrust_macros::ensures(result == 2)]
                thrust_macros::block_contract!(|x: i64| -> i64 {
                if x > 0 {
                    return 7; //~ ERROR: a path of a `block_contract!` block returns from the function the block is written in
                }
                2
            });
            z + 1
        });
        y + 1
    });
    r
}
fn main() {
    assert!(h(1) == 4);
}
