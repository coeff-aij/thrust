//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A `#[thrust::unreachable]` function passed to a verified function at an `Fn` bound: the
// verified body does not call it here.

#[thrust::unreachable]
fn helper(_x: i32) -> i32 {
    unimplemented!()
}

fn apply<F: Fn(i32) -> i32>(f: F, go: bool) -> i32 {
    if go {
        f(1)
    } else {
        0
    }
}

fn main() {
    assert!(apply(helper, false) == 0);
}
