//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `pass/traits/generic_requires_payload.rs`: `None` has no payload.

use thrust_macros::{context, ensures, requires};
use thrust_models::{exists, Model};

#[context]
#[requires(exists(|x: T::Ty| o == Some(x)))]
#[ensures(true)]
fn need<T: Model>(o: Option<T>) {}

#[requires(true)]
#[ensures(true)]
fn f(o: Option<usize>) {
    need(o);
}

fn main() {}
