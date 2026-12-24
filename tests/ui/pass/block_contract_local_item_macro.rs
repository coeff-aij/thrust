//@check-pass
//@compile-flags: -C debug-assertions=off
use thrust_macros::{context, ensures};
const K: i64 = 2;
macro_rules! local_k {
    () => {
        const K: i64 = 1;
    };
}

#[context]
#[ensures(result == x + 2)]
fn host(x: i64) -> i64 {
    #[thrust_macros::requires(true)]
    #[ensures(result == x + 2)]
    thrust_macros::block_contract!(|x: i64| -> i64 { x + K })
}

fn main() {
    assert!(host(0) == 2);
}
