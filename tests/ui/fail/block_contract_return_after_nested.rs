//@compile-flags: -C debug-assertions=off

// A `return` out of a block after a block nested in it: the nested block's value is not the
// outer block's.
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
            let z = block_contract!(
                |x: i64| -> i64
                ensures(result == x),
                { x }
            );
            if z < 0 {
                return 0;
            }
            z
        }
    );
    y
}

fn main() {
    let _ = f(rand());
}
