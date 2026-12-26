//@error-in-other-file: Unsat
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `With<A>`'s `run` is verified over `A`, assuming that `A`'s `cost` accepts any argument, which does not hold at
// the `A` of the function item given as a closure.

use thrust_macros::{ensures, post, pre, requires};

trait Cost {
    fn cost(x: i64) -> i64;
}

struct Positive;

#[thrust_macros::context]
impl Cost for Positive {
    #[requires(x > 0)]
    #[ensures(true)]
    fn cost(x: i64) -> i64 {
        assert!(x > 0);
        x
    }
}

trait Run {
    #[requires(true)]
    #[ensures(true)]
    fn run(x: i64) -> i64;
}

struct With<A> {
    a: A,
}

impl<A: Cost> Run for With<A> {
    fn run(x: i64) -> i64 {
        A::cost(x)
    }
}

#[requires(pre!(f(x)))]
#[ensures(post!(f(x), result))]
fn apply<F: Fn(i64) -> i64>(f: F, x: i64) -> i64 {
    f(x)
}

fn main() {
    apply(<With<Positive> as Run>::run, -5);
}
