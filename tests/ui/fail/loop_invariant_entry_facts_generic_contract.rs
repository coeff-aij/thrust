//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The loop changes `k` only through `r`, borrowed before it, by a trait method whose contract
// changes `*r`; `k == n + 7` is not kept, and `m` is.

use thrust_macros::{ensures, invariant, requires};
trait Bump {
    #[ensures(!x == *x + 1)]
    fn bump(x: &mut i64);
}
struct B;
impl Bump for B {
    fn bump(x: &mut i64) {
        *x += 1;
    }
}
#[requires(0 <= n && n < 1000)]
#[ensures(result == n + 7)]
fn offset<T: Bump>(n: i64) -> i64 {
    let mut k = n + 7;
    let m = n + 3;
    {
        let r = &mut k;
        let mut i = 0_i64;
        while i < n {
            invariant!(|i: i64, n: i64| 0 <= i && i <= n);
            T::bump(r);
            i += 1;
        }
    }
    k
}
fn main() {
    offset::<B>(3);
}
