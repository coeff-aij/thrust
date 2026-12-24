//@check-pass
//@compile-flags: -C debug-assertions=off

use thrust_macros::{context, ensures, requires};
#[requires(true)]
#[ensures(true)]
#[thrust::trusted]
fn rand() -> bool {
    unimplemented!()
}

#[ensures(result == a)]
#[context]
fn keep_argument(a: i64) -> i64 {
    let mut v = a;

    while rand() {
        thrust_macros::invariant!(|a: i64, v: i64| v == a);
        v = a;
    }

    v
}

fn main() {}
