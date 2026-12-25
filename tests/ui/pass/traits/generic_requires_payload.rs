//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The payload of an argument has the facts of its type where the precondition is checked: the variable
// of the `exists`, written in the precondition or in a predicate it calls, ranges over the values that
// have them.

use thrust_macros::{context, ensures, predicate, requires};
use thrust_models::{exists, Model};

#[context]
#[requires(exists(|x: T::Ty| o == Some(x)))]
#[ensures(true)]
fn need<T: Model>(o: Option<T>) {}

#[context]
#[predicate]
fn holds_one<T: Model>(o: Option<T>) -> bool {
    exists(|x: T::Ty| o == Some(x))
}

#[context]
#[requires(holds_one::<T>(o))]
#[ensures(true)]
fn need_by_predicate<T: Model>(o: Option<T>) {}

#[requires(o != None)]
#[ensures(true)]
fn f(o: Option<usize>) {
    need(o);
}

#[requires(o != None)]
#[ensures(true)]
fn g(o: Option<usize>) {
    need_by_predicate(o);
}

fn main() {}
