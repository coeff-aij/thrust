//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A generic function with a plain `for` loop gets the context and its `Model` bounds, which
// reach its callers. Callers at a struct that derives no `Model` and at a function pointer are
// accepted.
struct Opaque;

fn pass_through<T>(x: T) -> T {
    for _ in 0..3i64 {}
    x
}

fn nothing() {}

fn main() {
    let _ = pass_through(Opaque);
    let _ = pass_through(nothing as fn());
}
