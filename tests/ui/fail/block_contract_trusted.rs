//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
// A `#[thrust::trusted]` block, its attributes written on the call: its body, whose call of `big`
// does not meet `big`'s precondition and whose value nothing constrains, is not analyzed, and its
// contract is assumed after it:
// `r == 8` does not hold.
use thrust_macros::{ensures, requires};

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
    let r = #[thrust::trusted]
    #[requires(true)]
    #[ensures(result == 7)]
    thrust_macros::block_contract!(|n: i64| -> i64 {
        big(n);
        rand()
    });
    assert!(r == 8);
}
