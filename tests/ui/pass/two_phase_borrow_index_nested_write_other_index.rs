//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The reserved receiver is `s[i][0]`; the argument reads it, then overwrites `s[j]`, which is the
// pointer `s[i]` the receiver goes through when `i == j`. The receiver stays on the old element and
// holds its value before the call.
use thrust_macros::{ensures, requires};
trait Check {
    fn check(&mut self, k: i64);
}

impl Check for i64 {
    fn check(&mut self, k: i64) {
        assert!(*self == k);
    }
}

#[requires(
    i < (*s).len() && j < (*s).len() && 0 < (*(*s)[i]).len() && (*(*s)[i])[0] == 5 && 0 < (*b).len()
)]
#[ensures(true)]
fn go<'a>(s: &mut [&'a mut [i64]], b: &'a mut [i64], i: usize, j: usize) {
    s[i][0].check({
        let k = s[i][0];
        s[j] = b;
        k
    });
}

fn main() {}
