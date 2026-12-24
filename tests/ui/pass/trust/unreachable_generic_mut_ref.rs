//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A generic `#[thrust::unreachable]` function taking a `&mut`: its calls, at two instances, are on
// a path that does not run.

#[thrust::unreachable]
fn g<T>(_x: &mut T) {
    unimplemented!()
}

fn main() {
    let mut a = 1;
    let mut b = true;
    if a > 2 {
        g(&mut a);
        g(&mut b);
    }
    assert!(a == 1 && b);
}
