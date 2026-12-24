//@no-rustfix
//@compile-flags: -C debug-assertions=off
// `::block_contract!` names an external crate, not Thrust's macro: attributes on it are refused.
use thrust_macros::ensures;

#[ensures(result == 1)]
fn host() -> i64 {
    #[ensures(result == 1)]
    ::block_contract!(|| -> i64 { 1 }) //~ ERROR: read by Thrust
}

fn main() {
    assert!(host() == 1);
}
