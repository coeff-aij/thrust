//@check-pass
//@compile-flags: -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60
// `I::Item` is fixed by the equality `Item = &'a T`, so `#[context]` adds no `I::Item: Model`
// for the projection `proof_assert!` names: the predicate would shadow the `Model` impl of
// `&'a T`. The goal is trivially true.
#[thrust_macros::context]
pub fn fixed_item<'a, T: thrust_models::Model + 'a, I: IteratorSpec<Item = &'a T>>(mut iter: I) {
    let r = iter.next();
    thrust_macros::proof_assert!(|r: Option<I::Item>| r == r);
}
