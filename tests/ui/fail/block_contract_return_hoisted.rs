//@compile-flags: -C debug-assertions=off

// A `return` out of a block whose attributes are written on the call, which is hoisted: the
// error points at the call, as for a nested block.
#[thrust::trusted]
#[thrust::callable]
fn rand() -> i64 {
    unimplemented!()
}

fn f(x: i64) -> i64 {
    let y = #[thrust_macros::ensures(result == x)]
    thrust_macros::block_contract!(|x: i64| -> i64 { //~ ERROR: a path from `block_contract!` leaves the function before a `block_contract!` end marker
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
