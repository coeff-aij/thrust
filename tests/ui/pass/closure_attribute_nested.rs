//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// A closure written with attributes inside the body of another one, both with contracts.
use thrust_macros::{ensures, requires};
#[requires(thrust_macros::pre!(f(x)))]
#[ensures(thrust_macros::post!(f(x), result))]
fn apply<F: Fn(i64) -> i64>(f: F, x: i64) -> i64 {
    f(x)
}

#[requires(0 <= n && n < 1000)]
#[ensures(result == n + 2)]
fn twice(n: i64) -> i64 {
    apply(
        #[requires(0 <= y && y < 1000)]
        #[ensures(result == y + 2)]
        |y: i64| -> i64 {
            apply(
                #[requires(z < 2000)]
                #[ensures(result == z + 1)]
                |z: i64| -> i64 { z + 1 },
                y,
            ) + 1
        },
        n,
    )
}

fn main() {}
