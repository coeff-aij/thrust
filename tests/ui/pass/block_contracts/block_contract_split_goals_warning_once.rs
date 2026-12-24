//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// Without `THRUST_SPLIT`, `#[thrust::split_goals]` warns once for the host, not again for each of
// the functions its `block_contract!`s are copied into; the copies also carry the
// host's `#[thrust::reveal]`, and the host is generic and instantiated twice.
use thrust_macros::{predicate, requires};
use thrust_models::Model;
    #[predicate]
    #[thrust::opaque]
    pub fn big(x: i64) -> bool {
        x > 10
    }

    #[thrust::split_goals]
    #[thrust::reveal]
    #[requires(true)]
    pub fn host<T: Copy + Model>(t: T) -> i64 {
        let a =
            #[thrust_macros::ensures(big(result))]
            thrust_macros::block_contract!(|| -> i64 { 11 });
        let b =
            #[thrust_macros::ensures(big(result))]
            thrust_macros::block_contract!(|| -> i64 { 12 });
        a + b
    }

fn main() { let _ = host(1i64); let _ = host(2u8); }
