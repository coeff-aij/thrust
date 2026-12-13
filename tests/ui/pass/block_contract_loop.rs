//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_macros::block_contract;
fn main() {
    let mut i = 0i64;
    let k = 7i64;
    block_contract!(
        |mut i: i64| -> ()
        requires(i == 0),
        ensures(i == 10),
        {
            while i < 10 {
                i += 1;
            }
        }
    );
    assert!(i == 10 && k == 7);
}
