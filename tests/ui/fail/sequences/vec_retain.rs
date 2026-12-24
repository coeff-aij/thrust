//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `retain` asks the closure's precondition of every element of the vector.
use thrust_macros::{context, ensures, requires};
use thrust_models::{forall, model::Int};
#[context]
#[requires(true)]
#[ensures((!v).len() <= (*v).len() && forall(|k: Int| 0 <= k && k < (!v).len() ==> (!v)[k] > 0))]
fn positives(v: &mut Vec<i64>) {
    v.retain(
        #[requires(*x > 0)]
        #[ensures(result == (*x > 0))]
        |x: &i64| -> bool { *x > 0 });
}

fn main() {}
