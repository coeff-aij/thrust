//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// A user macro whose arguments read as expressions and contain a closure without clause
// attributes is passed through unchanged.
macro_rules! apply_to {
    ($f:expr, $x:expr) => {
        $f($x)
    };
}

fn main() {
    let r = apply_to!(|x: i64| x + 1, 4);
    assert!(r == 5);
}
