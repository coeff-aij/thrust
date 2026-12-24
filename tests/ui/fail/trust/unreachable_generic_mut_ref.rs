//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `pass/trust/unreachable_generic_mut_ref.rs`: the call of `g` runs.

#[thrust::unreachable]
fn g<T>(_x: &mut T) {
    unimplemented!()
}

fn main() {
    let mut a = 1;
    let mut b = true;
    if a < 2 {
        g(&mut a);
        g(&mut b);
    }
    assert!(b);
}
