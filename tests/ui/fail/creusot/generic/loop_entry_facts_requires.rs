//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60
// The `pass` file without the `requires` about the histories of `it`: the assertion on each item
// no longer follows.
use thrust_macros::{context, ensures, requires};
use thrust_models::model::{Int, Mut, Seq};
use thrust_models::{exists, forall, FnParam, Ghost, Model};

#[requires(I::inv(it))]
#[context]
pub fn check<I: IteratorSpec<Item = (usize, usize)>>(it: I) {
    for x in it {
        assert!(x.0 == x.1);
    }
}
