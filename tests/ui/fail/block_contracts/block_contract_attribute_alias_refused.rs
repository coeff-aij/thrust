//@no-rustfix
//@compile-flags: -C debug-assertions=off
// Attributes on a call through an alias of `thrust_macros` are refused: an attribute macro cannot
// tell that the path is Thrust's macro.
use thrust_macros as tm;
use thrust_macros::ensures;

#[ensures(result == 1)]
fn host() -> i64 {
    #[ensures(result == 1)]
    tm::block_contract!(|| -> i64 { 1 }) //~ ERROR: read by Thrust
}

fn main() {
    assert!(host() == 1);
}
