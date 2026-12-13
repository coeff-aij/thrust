//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `all` returns `false` where the predicate rejects an item.
use thrust_macros::closure;
fn main() {
    let v = [1i64, -5, 3];
    let b = v.iter().all(closure!(
        requires(true),
        ensures(result == (*x > 0)),
        |x: &i64| -> bool { *x > 0 },
    ));
    assert!(b);
}
