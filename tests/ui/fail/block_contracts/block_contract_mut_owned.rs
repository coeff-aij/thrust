//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
fn main() {
    let mut x = 5i64;
    let y =
        #[thrust_macros::requires(x == 5)]
        #[thrust_macros::ensures(old!(x) == 5 && x == 6 && result == 7)]
        thrust_macros::block_contract!(|mut x: i64| -> i64 {
            x += 1;
            x + 1
        });
    assert!(y == x);
}
