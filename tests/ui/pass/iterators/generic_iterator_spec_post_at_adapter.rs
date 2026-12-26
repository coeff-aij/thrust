//@check-pass
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `step` states `next`'s contract over `I: IteratorSpec` and is used at `Enumerate`, whose impl of
// `Iterator` takes any inner iterator while its `IteratorSpec` needs the inner one's: `post!` reads
// std.rs's contract at both.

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
    assert!(first == Some((0, 3)));
}
