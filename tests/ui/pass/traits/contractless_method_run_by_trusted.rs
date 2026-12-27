//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The impl of `Set` accepts every argument, as the contract of `go` needs, which only a trusted
// function calls. A method that does not accept every argument has its precondition on the trait
// (`SetAbove`).

use thrust_macros::{context, ensures, predicate, requires};
use thrust_models::Model;

trait Set {
    fn set(&self);
}

impl Set for i64 {
    fn set(&self) {
        assert!(*self > 5 || *self <= 5);
    }
}

#[requires(true)]
#[ensures(true)]
fn go<T: Model + Set>(t: T) {
    t.set()
}

trait SetAbove: Model {
    #[predicate]
    fn accepted(&self) -> bool;

    #[requires(Self::accepted(self))]
    #[ensures(true)]
    fn set_above(&self);
}

#[context]
impl SetAbove for i64 {
    #[predicate]
    fn accepted(&self) -> bool {
        *self > 5
    }

    fn set_above(&self) {
        assert!(*self > 5);
    }
}

#[context]
#[requires(T::accepted(&t))]
#[ensures(true)]
fn go_above<T: SetAbove>(t: T) {
    t.set_above()
}

#[thrust::trusted]
#[requires(true)]
#[ensures(true)]
fn start() {
    go(1i64);
    go_above(7i64)
}

fn main() {
    start()
}
