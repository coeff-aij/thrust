//@check-pass
//@compile-flags: -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60
// `IteratorSpec` declares `Item: Model` as an associated-type bound of its supertrait, so it is
// implied for `I::Item`. With `Item = &'a T` the implied `&'a T: Model` must not shadow the
// `Model` impl of `&'a T`: the goal is trivially true and `<&'a T as Model>::Ty` still normalizes.
#[thrust_macros::context]
pub fn fixed_item<'a, T: thrust_models::Model + 'a, I: IteratorSpec<Item = &'a T>>(mut iter: I) {
    let r = iter.next();
    thrust_macros::proof_assert!(|r: Option<I::Item>| r == r);
}
