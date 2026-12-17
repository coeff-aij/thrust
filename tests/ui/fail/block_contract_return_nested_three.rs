//@compile-flags: -C debug-assertions=off
// A `return` in the innermost of three nested blocks leaves each of them, and is reported once,
// at the `return`.
use thrust_macros::block_contract;
fn h(x: i64) -> i64 {
    let r = block_contract!(|x: i64| -> i64 ensures(result == 4), {
        let y = block_contract!(|x: i64| -> i64 ensures(result == 3), {
            let z = block_contract!(|x: i64| -> i64 ensures(result == 2), {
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
