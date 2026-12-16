//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
// A `#[thrust::trusted]` block: its body, whose call of `big` does not meet `big`'s
// precondition, is not analyzed, and its contract is assumed after it: `r == 8` does not hold.
use thrust_macros::{block_contract, ensures, requires};

#[requires(x > 100)]
#[ensures(result == x)]
fn big(x: i64) -> i64 {
    x
}

#[thrust::trusted]
#[thrust::callable]
fn rand() -> i64 {
    unimplemented!()
}

fn main() {
    let n = rand();
    let r = block_contract!(
        #[thrust::trusted]
        |n: i64| -> i64
        requires(true),
        ensures(result == 7),
        {
            big(n);
            7
        }
    );
    assert!(r == 8);
}
