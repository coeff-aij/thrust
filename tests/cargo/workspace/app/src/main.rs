// `arith` depends on `thrust_macros`, which this crate names only after it.
use arith::inc;

// The contract `arith` verifies, given to this crate as the spec of a function of another crate.
#[thrust::extern_spec_fn]
#[thrust_macros::requires(x >= 0)]
#[thrust_macros::ensures(result > x)]
fn _extern_spec_inc(x: i64) -> i64 {
    inc(x)
}

fn main() {
    assert!(inc(1) > 1);
}
