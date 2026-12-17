//@compile-flags: -C debug-assertions=off

// A `return` out of a block in a loop the host leaves only by it: the code after the block does
// not reach the host's return, which the `return` reaches.
use thrust_macros::block_contract;
#[thrust::trusted]
#[thrust::callable]
fn rand() -> i64 {
    unimplemented!()
}

fn f(mut x: i64) -> i64 {
    loop {
        x = block_contract!(
            |x: i64| -> i64
            ensures(result == x - 1),
            {
                if x < 0 {
                    return 0; //~ ERROR: a path of a `block_contract!` block returns from the function the block is written in
                }
                x - 1
            }
        );
    }
}

fn main() {
    let _ = f(rand());
}
