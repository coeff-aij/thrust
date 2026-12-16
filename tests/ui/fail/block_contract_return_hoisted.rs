//@compile-flags: -C debug-assertions=off

// A `return` out of a block whose attributes are written on the call: the error points at the
// call, as for a block written without attributes.
#[thrust::trusted]
#[thrust::callable]
fn rand() -> i64 {
    unimplemented!()
}

fn f(x: i64) -> i64 {
    let y = #[thrust_macros::ensures(result == x)]
    thrust_macros::block_contract!(|x: i64| -> i64 { //~ ERROR: a path of a `block_contract!` block returns from the function the block is written in
        if x < 0 {
            return 0;
        }
        x
    });
    y
}

fn main() {
    let _ = f(rand());
}
