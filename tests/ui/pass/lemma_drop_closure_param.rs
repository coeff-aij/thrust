//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `stays` gets the relation of the state before and after a call from its `requires`; the drop of
// `f` adds nothing.
use thrust_models::model::{Closure, Mut};

#[thrust_macros::lemma]
#[thrust_macros::requires(thrust_macros::post!(f(), ()))]
#[thrust_macros::ensures(thrust_macros::post!(f(), ()))]
fn stays<F: FnMut()>(f: Closure<F>) {}

fn main() {}
