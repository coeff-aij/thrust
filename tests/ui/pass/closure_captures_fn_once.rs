//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// Passed straight to `apply` to keep the closure `FnOnce`: binding it to a `let` first
// makes it `FnMut`, which holds its upvars behind another `Mut`.
use thrust_macros::{closure, ensures, requires};
#[requires(thrust_macros::pre!(f(x)))]
#[ensures(thrust_macros::post!(f(x), result))]
fn apply<F: FnOnce(i32) -> i32>(x: i32, f: F) -> i32 {
    f(x)
}

fn main() {
    let mut acc = 0;
    let r = apply(
        3,
        closure!(
            captures(acc: &mut i32),
            ensures(result == x + 1 && !acc == *acc + 1),
            |x: i32| -> i32 { acc += 1; x + acc },
        ),
    );
    assert!(r == 4);
}
