//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// Of two items with the greatest key, `max_by_key` returns the last, not the first.
fn main() {
    let mut v: Vec<u32> = Vec::new();
    v.push(2);
    v.push(3);
    let key =
        #[thrust_macros::requires(true)]
        #[thrust_macros::ensures(result == *x / 2)]
        |x: &u32| -> u32 { *x / 2 };
    let m = v.into_iter().max_by_key(key);
    assert!(m == Some(2));
}
