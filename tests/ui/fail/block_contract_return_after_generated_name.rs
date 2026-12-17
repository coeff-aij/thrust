//@compile-flags: -C debug-assertions=off
// The names the expansion binds are its own: a variable of the body with the same name is
// another, so mentioning it does not end the block for the check of `return`.
use thrust_macros::block_contract;
#[thrust::trusted]
#[thrust::callable]
fn rand() -> i64 {
    unimplemented!()
}

fn f(x: i64) -> i64 {
    let y = block_contract!(
        |x: i64| -> i64
        ensures(result == x),
        {
            let __block_contract_branch = true;
            let _ = __block_contract_branch;
            let __block_contract_result = x;
            if x < 0 {
                return 0; //~ ERROR: a path of a `block_contract!` block returns from the function the block is written in
            }
            __block_contract_result
        }
    );
    y
}

fn main() {
    let _ = f(rand());
}
