//@compile-flags: -C debug-assertions=off

// A `return` out of the block leaves the code under the contract before its end.
use thrust_macros::block_contract;
#[thrust::trusted]
#[thrust::callable]
fn rand() -> i64 {
    unimplemented!()
}

fn f(x: i64) -> i64 {
    let y = block_contract!( //~ ERROR: a path of a `block_contract!` block returns from the function the block is written in
        |x: i64| -> i64
        ensures(result == x),
        {
            if x < 0 {
                return 0;
            }
            x
        }
    );
    y
}

fn main() {
    let _ = f(rand());
}
