//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_CHECK_OVERFLOW=all

// The twin of `fail/integers/int_range_all_cast_narrow.rs`: half an `i32` has room for the
// increment.

#[thrust::callable]
fn f(x: i64) {
    let y = (x as i32) / 2;
    let z = y + 1;
    assert!(z > y);
}

fn main() {}
