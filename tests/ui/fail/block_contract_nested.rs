//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
// A block inside another: the inner one is copied into a function nested in the outer one's copy
// and in place alike. The outer `ensures` is all the caller knows: `y == x + 3` does not hold.
use thrust_macros::block_contract;
#[thrust::trusted]
#[thrust::callable]
fn rand() -> i64 {
    unimplemented!()
}
fn main() {
    let x = rand();
    let y = block_contract!(
        |x: i64| -> i64
        ensures(result == x + 2),
        {
            let z = block_contract!(
                |x: i64| -> i64
                ensures(result == x + 1),
                { x + 1 }
            );
            z + 1
        }
    );
    assert!(y == x + 3);
}
