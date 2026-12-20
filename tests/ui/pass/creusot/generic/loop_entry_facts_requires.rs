//@check-pass
//@compile-flags: -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60
// The `for` loop has no `invariant!`. The `requires` of `check` about every history of `it` is a
// fact the loop keeps from its entry, so the assertion on each item follows from it and the
// history the loop's ghosts record.
use thrust_macros::{context, ensures, requires};
use thrust_models::model::{Int, Mut, Seq};
use thrust_models::{exists, forall, FnParam, Ghost, Model};

#[requires(forall(|
    s: Seq<(thrust_models::model::UInt, thrust_models::model::UInt)>,
    it2: <I as Model>::Ty
|
    I::produces(it, s, it2) ==> forall(|i: Int| 0 <= i && i < s.len() ==> s[i].0 == s[i].1)))]
#[requires(I::inv(it))]
#[context]
pub fn check<I: IteratorSpec<Item = (usize, usize)>>(it: I) {
    for x in it {
        assert!(x.0 == x.1);
    }
}
