//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `T` stands for a `&mut`, whose final value its contract reads: the refinement of a payload that
// holds the same `&mut` may not name `kept`.

use thrust_macros::{context, ensures, logic, requires};
use thrust_models::model::Int;
use thrust_models::{Ghost, Model};

enum Wrap<T> {
    Of(T),
}

trait Last: Model {
    #[logic]
    fn last(self) -> Int;
}

impl Last for &mut i64 {
    #[logic]
    fn last(self) -> Int {
        !self
    }
}

#[context]
#[requires(*borrow.0 == 1 && T::last(borrow.1) == !borrow.0)]
#[ensures(!borrow.0 == 0)]
fn store<T: Last>(borrow: (&mut i64, Ghost<T>)) {
    let wrap = Wrap::Of(borrow);
    let Wrap::Of((payload, _kept)) = wrap;
    *payload = 5;
}

#[requires(*target == 1)]
#[ensures(true)]
fn keep_and_store(target: &mut i64) {
    let kept: Ghost<&mut i64> = ghost!(target);
    let borrow = (target, kept);
    store(borrow);
}

fn main() {
    let mut a = 1_i64;
    keep_and_store(&mut a);
}
