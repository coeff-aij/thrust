//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// A closure written with attributes inside the body of another one, both with contracts.
#[thrust_macros::requires(thrust_macros::pre!(f(x)))]
#[thrust_macros::ensures(thrust_macros::post!(f(x), result))]
fn apply<F: Fn(i64) -> i64>(f: F, x: i64) -> i64 {
    f(x)
}

#[thrust_macros::requires(n >= 0 && n < 1000)]
#[thrust_macros::ensures(result == n + 2)]
fn twice(n: i64) -> i64 {
    apply(
        #[thrust_macros::requires(y >= 0 && y < 1000)]
        #[thrust_macros::ensures(result == y + 2)]
        |y: i64| -> i64 {
            apply(
                #[thrust_macros::requires(z < 2000)]
                #[thrust_macros::ensures(result == z + 1)]
                |z: i64| -> i64 { z + 1 },
                y,
            ) + 1
        },
        n,
    )
}

fn main() {}
