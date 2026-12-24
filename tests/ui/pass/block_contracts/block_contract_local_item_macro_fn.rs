//@check-pass
//@compile-flags: -C debug-assertions=off
// The twin of `fail/block_contracts/block_contract_local_item_macro_fn.rs`: no macro declares a
// local `g`.
use thrust_macros::{context, ensures};
#[ensures(result == a + 2)]
fn g(a: i64) -> i64 {
    a + 2
}

#[context]
#[ensures(result == x + 2)]
fn host(x: i64) -> i64 {
    #[thrust_macros::requires(true)]
    #[ensures(result == x + 2)]
    thrust_macros::block_contract!(|x: i64| -> i64 { g(x) })
}

fn main() {
    assert!(host(0) == 2);
}
