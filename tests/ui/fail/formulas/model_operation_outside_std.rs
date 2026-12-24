//@compile-flags: -C debug-assertions=off

// `#[thrust::def::model_operation]` leaves a function untyped, as an operation on models of the
// injected `std.rs` is; a function of the crate cannot be one.

#[thrust::def::model_operation]
fn op(x: i32) -> i32 { //~ ERROR: a function of the crate cannot be one
    x
}

fn main() {
    let _ = op(1);
}
