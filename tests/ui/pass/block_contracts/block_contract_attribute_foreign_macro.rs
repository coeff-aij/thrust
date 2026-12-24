//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// In the attribute form, a call of another macro named `block_contract` is rustc's to resolve, as
// in the macro form: the user's macro gives 7.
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
    thrust_macros::block_contract!(|| -> i64 { other::block_contract!(|| -> i64 { 1 }) })
}

fn main() {
    assert!(host() == 7);
}
