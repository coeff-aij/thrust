//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A closure type parameter inside a path type in a formula signature is modelled once: the
// `Holder<F>` result is `(Closure<F>,)`, so `result.0 != f` compares two `Closure<F>`.
use thrust_macros::ensures;
use thrust_models::Model;
use thrust_models::model::Closure;

struct Holder<F> {
    f: F,
}

impl<F> Model for Holder<F> {
    type Ty = (Closure<F>,);
}

#[ensures(result.0 != f)]
fn hold<F: Fn()>(f: F) -> Holder<F> {
    Holder { f }
}

fn main() {}
