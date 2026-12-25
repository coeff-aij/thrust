//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The closure bound of `F` is a supertrait of the trait that bounds it.
trait Callback: FnMut() -> i64 {}
impl<F: FnMut() -> i64> Callback for F {}

fn call_twice<F: Callback>(mut f: F) -> i64 {
    f() + f()
}

fn main() {
    let mut n: i64 = 1;
    let r = call_twice(|| {
        n += 1;
        n
    });
    assert!(r == 4);
}
