//@error-in-other-file: Unsat
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of the pass test, with a wrong first item.

use thrust_macros::{ensures, post, pre, requires};
use thrust_models::Model;

#[requires(pre!(<I as Iterator>::next(it)))]
#[ensures(post!(<I as Iterator>::next(it), result))]
fn step<I: IteratorSpec>(it: &mut I) -> Option<I::Item>
where
    I::Item: Model,
{
    it.next()
}

fn main() {
    let mut items = (3..5_i64).enumerate();
    let first = step(&mut items);
    assert!(first == Some((0, 4)));
}
