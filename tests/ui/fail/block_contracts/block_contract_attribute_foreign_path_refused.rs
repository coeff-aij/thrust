//@no-rustfix
//@compile-flags: -C debug-assertions=off
// Attributes on a call of another path that ends in `block_contract` are refused: an attribute
// macro cannot tell whether it is Thrust's macro.
use thrust_macros::ensures;
mod other {
    macro_rules! block_contract {
        ($($t:tt)*) => {
            7i64
        };
    }
    pub(crate) use block_contract;
}

#[ensures(result == 7)]
fn host() -> i64 {
    #[ensures(result == 7)]
    other::block_contract!(|| -> i64 { 1 }) //~ ERROR: read by Thrust
}

fn main() {
    assert!(host() == 7);
}
