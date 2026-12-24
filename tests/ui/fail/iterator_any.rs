//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `any` returns `true` where the predicate accepts an item.
fn main() {
    let v = [1i64, 5, 3];
    let b = v.iter().any(
        #[thrust_macros::requires(true)]
        #[thrust_macros::ensures(result == (*x > 4))]
        |x: &i64| -> bool { *x > 4 });
    assert!(!b);
}
