//@compile-flags: -C debug-assertions=off
// A `thrust::` attribute Thrust does not read is an error, on a function and on a parameter,
// as a removed attribute or a typo would otherwise be ignored.

#[thrust::ignored] //~ ERROR: unrecognized attribute `thrust::ignored`
fn f(x: i64) -> i64 {
    x
}

#[thrust::trusted]
fn g(#[thrust::open_inv_typo] x: i64) -> i64 { //~ ERROR: unrecognized attribute `thrust::open_inv_typo`
    x
}

fn main() {}
