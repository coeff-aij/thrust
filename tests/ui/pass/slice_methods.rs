//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

use thrust_macros::{ensures, requires};
#[thrust::trusted]
#[requires(true)]
#[ensures(
    (*result).len() == 4
    && (*result)[0] == 10
    && (*result)[1] == 20
    && (*result)[2] == 30
    && (*result)[3] == 40
)]
fn slice() -> &'static [i32] {
    unimplemented!()
}

fn main() {
    let slice = slice();
    assert!(!slice.is_empty());
    assert!(*slice.first().unwrap() == 10);
    assert!(*slice.get(1).unwrap() == 20);
    assert!(*<[i32] as std::ops::Index<usize>>::index(slice, 2) == 30);
    assert!(*slice.last().unwrap() == 40);
    assert!(slice.get(4).is_none());
}
