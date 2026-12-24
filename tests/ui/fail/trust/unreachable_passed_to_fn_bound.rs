//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `pass/trust/unreachable_passed_to_fn_bound.rs`: the verified body calls `helper`.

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
    apply(helper, true);
}
