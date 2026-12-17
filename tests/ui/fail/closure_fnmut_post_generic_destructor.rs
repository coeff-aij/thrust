//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60
use thrust_macros::{closure, ensures, requires};
use thrust_models::{forall, model::Closure};

struct W<'a>(&'a mut i64);

impl<'a> thrust_models::Model for W<'a> {
    type Ty = (thrust_models::model::Mut<thrust_models::model::Int>,);
}

impl<'a> Drop for W<'a> {
    fn drop(&mut self) {
        *self.0 = 5;
    }
}

#[requires(forall(|c: Closure<F>| thrust_macros::pre!(c())))]
#[ensures(thrust_macros::hist_inv!(f, f))]
#[ensures(thrust_macros::post!(f(), result))]
fn call<F: FnMut() -> i64>(mut f: F) -> i64 {
    f()
}

fn main() {
    let mut n: i64 = 0;
    let mut w = W(&mut n);
    let c = closure!(
        captures(w: &mut W<'_>),
        requires(true),
        ensures(result == 0),
        ensures(!w == *w),
        move || -> i64 {
            let _x = &mut w;
            0
        },
    );
    let _r = call(c);
    // `call` drops `f`, which runs `W::drop`: `n` is 5.
    assert!(n == 0);
}
