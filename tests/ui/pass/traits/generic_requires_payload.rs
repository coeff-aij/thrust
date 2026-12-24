//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The payload of an argument has the facts of its type where the precondition is checked: the variable
// of the `exists` ranges over the values that have them.

use thrust_macros::{context, ensures, requires};
use thrust_models::{exists, Model};

#[context]
#[requires(exists(|x: T::Ty| o == Some(x)))]
#[ensures(true)]
fn need<T: Model>(o: Option<T>) {}

#[requires(o != None)]
#[ensures(true)]
fn f(o: Option<usize>) {
    need(o);
}

fn main() {}
