//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// An extern spec whose tail call puts its parameter inside a function pointer type
// (`f::<fn(T) -> T, T>`) is bound by unifying the tail call's arguments with the call's.
use thrust_macros::ensures;
use thrust_models::Model;

fn f<A, B>(_b: B) -> i32 {
    1
}

#[thrust::extern_spec_fn]
#[ensures(result == 1)]
fn _extern_spec_f<T: Model>(b: T) -> i32 {
    f::<fn(T) -> T, T>(b)
}

fn main() {
    let r = f::<fn(i32) -> i32, i32>(5);
    assert!(r == 2);
}
