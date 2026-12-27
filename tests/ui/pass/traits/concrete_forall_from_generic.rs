//@check-pass
//@compile-flags: -Adead_code -Aunused_variables -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A `forall` at `T::Ty` gives one at `usize` where the formula asks of the variable that it is a `usize`.

use thrust_macros::{context, ensures, predicate, requires};
use thrust_models::{exists, forall, implies, model::Int, Model};

#[thrust::opaque]
#[predicate]
fn odd(x: usize) -> bool {
    exists(|k: Int| x == k + k + 1)
}

trait Mark: Model + Sized {
    #[predicate]
    fn mark(x: Self) -> bool;
}

impl Mark for usize {
    #[predicate]
    fn mark(x: Self) -> bool {
        odd(x)
    }
}

#[thrust::trusted]
#[context]
#[requires(true)]
#[ensures(forall(|x: T::Ty| T::mark(x)))]
fn all_marked<T: Mark>(_t: T) {}

#[requires(forall(|x: <usize as Model>::Ty| implies(x >= 0, odd(x))))]
#[ensures(true)]
fn all_odd() {}

#[requires(true)]
#[ensures(true)]
fn of_every_value() {
    all_marked(1usize);
    all_odd();
}

fn main() {}
