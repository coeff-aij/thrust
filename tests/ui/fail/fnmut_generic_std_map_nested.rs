//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

use thrust_macros::{closure, ensures, requires};
use thrust_models::{exists, forall, model::{Int, Seq}, Model};

// std's `Map` holding an `FnMut` closure, given to a function generic over the iterator. The
// specs of `std.rs` that name `Map` read the closure only together with `hist_inv!`, so the call
// uses `first`'s contract as instantiated at the closure.
#[requires(I::inv(it))]
#[ensures(forall(|x: Int|
    result == Some(x) ==> exists(|i: <I as Model>::Ty| I::produces(it, Seq::singleton(x), i))))]
fn first<I: Iterator<Item = i64> + IteratorSpec>(mut it: I) -> Option<i64> {
    it.next()
}

fn main() {
    let mut cnt: i64 = 0;
    let c = closure!(
        captures(cnt: &mut &mut i64),
        requires(0 <= x && x < 1000),
        ensures(*(!cnt) == *(*cnt) + 1 && result == x * 2),
        ensures(!(!cnt) == !(*cnt)),
        |x: i64| -> i64 {
            cnt += 1;
            x * 2
        },
    );
    let r = first((0..10).map(c));
    assert!(matches!(r, Some(2)) || matches!(r, None));
}
