//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A payload without a borrow in it is borrowed only after the parameters were made: a refinement of
// it names any of them, also a value of a type parameter.

use thrust_macros::{context, logic, sig};
use thrust_models::model::Int;
use thrust_models::Model;

enum Wrap<T> {
    Of(T),
}

impl<T: Model> Model for Wrap<T> {
    type Ty = Wrap<<T as Model>::Ty>;
}

trait Bound: Model {
    #[logic]
    fn bound(self) -> Int;
}

impl Bound for i64 {
    #[logic]
    fn bound(self) -> Int {
        3
    }
}

#[context]
#[sig(fn(limit: T, wrap: Wrap<{ v: i64 | v < T::bound(limit) }>) -> { r: i64 | r < T::bound(limit) })]
fn unwrap<T: Bound>(limit: T, wrap: Wrap<i64>) -> i64 {
    let Wrap::Of(v) = wrap;
    v
}

fn main() {
    assert!(unwrap(7_i64, Wrap::Of(2)) < 3);
}
