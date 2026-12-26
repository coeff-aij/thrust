//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The bounds checks read the length from the `&mut [i32]` itself (`PtrMetadata(copy v)`), which does
// not reborrow it: the length `len()` returned is still that of the slice.
#[thrust::callable]
fn check(v: &mut [i32], i: usize) {
    if i < v.len() {
        v[i] = 7;
        assert!(v[i] == 7);
    }
}

fn main() {}
