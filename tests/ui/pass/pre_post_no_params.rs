//@check-pass
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `pre!` and `post!` of functions without parameters: named by a path, a trait method at a type
// parameter, and a function item a closure type parameter stands for.

use thrust_macros::{ensures, post, pre, requires};
use thrust_models::Model;

#[requires(true)]
#[ensures(result == 3)]
fn three() -> i64 {
    3
}

#[requires(pre!(three()))]
#[ensures(post!(three(), result))]
fn again() -> i64 {
    three()
}

trait Make: Model + Sized {
    fn make() -> Self;
}

impl Make for i64 {
    fn make() -> i64 {
        7
    }
}

#[requires(pre!(<T as Make>::make()))]
#[ensures(post!(<T as Make>::make(), result))]
fn made<T: Make>() -> T {
    T::make()
}

#[requires(pre!(f()))]
#[ensures(post!(f(), result))]
fn run<F: Fn() -> i64>(f: F) -> i64 {
    f()
}

fn main() {
    assert!(again() == 3);
    assert!(made::<i64>() == 7);
    assert!(run(three) == 3);
}
