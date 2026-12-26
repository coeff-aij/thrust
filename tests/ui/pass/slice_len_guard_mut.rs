//@check-pass
//@compile-flags: -C debug-assertions=off -C opt-level=2
//@rustc-env: THRUST_OPTIMIZED_MIR=1
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The length `len()` returns describes the referent the guarded index reads and writes.
#[thrust::callable]
fn check(v: &mut [i32], i: usize) {
    if i < v.len() {
        v[i] = 7;
        assert!(v[i] == 7);
    }
}

fn main() {}
