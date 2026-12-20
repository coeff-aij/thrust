//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `g` calls itself at `&mut F`, a type larger than `F` at every level, as a polymorphically
// recursive function does. It is verified once over `F`, so no instance is analyzed and the check
// terminates; the call `f(1)` has no precondition to rely on, which the solver refutes. The test
// pins that termination, not the verdict.

#[thrust::callable]
fn g<F: FnMut(i32) -> i32>(mut f: F, n: i32) -> i32 {
    if n <= 0 {
        f(1)
    } else {
        g(&mut f, n - 1)
    }
}

fn inc(x: i32) -> i32 {
    x + 1
}

#[thrust::callable]
fn caller() {
    g(inc, 3);
}

fn main() {}
