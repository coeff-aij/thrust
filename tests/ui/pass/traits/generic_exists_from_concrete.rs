//@check-pass
//@compile-flags: -Adead_code -Aunused_variables -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The witness of an `exists` at `usize` is one of an `exists` at `T::Ty` where the formula says that it is
// a `usize`.

use thrust_macros::{context, ensures, predicate, requires};
use thrust_models::{exists, model::Int, Model};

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

#[context]
#[requires(exists(|x: T::Ty| T::mark(x)))]
#[ensures(true)]
fn some_marked<T: Mark>(_t: T) {}

#[requires(exists(|x: <usize as Model>::Ty| x >= 0 && odd(x)))]
#[ensures(true)]
fn some_odd() {
    some_marked(1usize);
}

fn main() {}
