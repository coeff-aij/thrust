//@compile-flags: -C debug-assertions=off
// Another macro named `block_contract` in a block is called in place with `@in_place` before its
// arguments, as `block_contract!` is: one that does not accept the token does not compile.
use thrust_macros::block_contract;
mod other {
    macro_rules! block_contract {
        (|| -> i64 $($t:tt)*) => {
            7i64
        };
    }
    pub(crate) use block_contract;
}
fn main() {
    let r = block_contract!(|| -> i64 ensures(result == 7), {
        other::block_contract!(|| -> i64 ensures(result == 1), { 1 }) //~ ERROR: no rules expected
    });
    assert!(r == 7);
}
