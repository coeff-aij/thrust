//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// A `#[thrust::trusted]` block in a generic function, hoisted next to it with its generics: the
// contract is assumed at the block, whose body gives no fact of its value, so
// `result == n + 2`, the host's `ensures`, does not follow.
use thrust_macros::{ensures, requires};

#[requires(true)]
#[ensures(result == n + 2)]
fn step<T: Copy>(x: T, n: i64) -> i64 {
    let _ = x;
    #[thrust::trusted]
    #[requires(true)]
    #[ensures(result == n + 1)]
    thrust_macros::block_contract!(|n: i64| -> i64 {
        let _ = n;
        rand()
    })
}

#[thrust::trusted]
#[thrust::callable]
fn rand() -> i64 {
    unimplemented!()
}

fn main() {
    assert!(step(true, 1) == 2);
}
