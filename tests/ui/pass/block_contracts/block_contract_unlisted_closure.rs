//@check-pass
//@compile-flags: -C debug-assertions=off
// The twin of `fail/block_contracts/block_contract_unlisted_closure.rs`: no variable shadows the
// module's `foo`, and a variable the body uses is a parameter.
use thrust_macros::{context, ensures};
fn foo(a: i64) -> i64 {
    a + 10
}

#[context]
#[ensures(result == 11)]
fn host() -> i64 {
    let k = 1i64;
    #[thrust_macros::requires(true)]
    #[ensures(result == 10 + k)]
    thrust_macros::block_contract!(|k: i64| -> i64 { foo(k) })
}

fn main() {
    assert!(host() == 11);
}
