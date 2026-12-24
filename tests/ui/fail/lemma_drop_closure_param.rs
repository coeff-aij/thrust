//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The drop of a closure in a lemma does not resolve its state: `post!` at a state that is not
// resolved does not give `post!` of the resolved one.
use thrust_models::model::{Closure, Mut};

#[thrust_macros::lemma]
#[thrust_macros::requires(thrust_macros::post!(Mut::new(f, f)(), ()))]
#[thrust_macros::ensures(thrust_macros::post!(f(), ()))]
fn stays<F: FnMut()>(f: Closure<F>) {}

fn main() {}
