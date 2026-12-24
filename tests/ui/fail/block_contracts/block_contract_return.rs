//@compile-flags: -C debug-assertions=off

// A `return` out of the block leaves the code under the contract before its end.
#[thrust::trusted]
#[thrust::callable]
fn rand() -> i64 {
    unimplemented!()
}

fn f(x: i64) -> i64 {
    let y =
        #[thrust_macros::ensures(result == x)]
        thrust_macros::block_contract!(|x: i64| -> i64 {
            if x < 0 {
                return 0; //~ ERROR: a path of a `block_contract!` block returns from the function the block is written in
            }
            x
        });
    y
}

fn main() {
    let _ = f(rand());
}
