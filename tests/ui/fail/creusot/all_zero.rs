//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// The loop writes `1`, so the claim that every element ends up zero is false of every
// non-empty vector.
use thrust_macros::ensures;
use core::slice::IterMut;
use thrust_models::forall;
use thrust_models::model::{Int, Mut, Seq, UInt};
use thrust_models::{FnParam, Ghost};

#[ensures(
    (!v).len() == (*v).len() && forall(|i: Int| (0 <= i && i < (!v).len()) ==> ((!v)[i] == 0))
)]
fn all_zero(v: &mut Vec<usize>) {
    for x in v.iter_mut() {
        thrust_macros::invariant!(|
            iter: IterMut<'_, usize>,
            iter_old: Ghost<IterMut<'_, usize>>,
            produced: Ghost<Seq<Mut<UInt>>>,
            v: FnParam<&mut Vec<usize>>
        |
            iter_old.0 == *v.at_entry()
            && iter_old.1 == !v.at_entry()
            && iter_old.2 == 0
            && forall(|i: Int| (0 <= i && i < produced.len()) ==> (!produced[i] == 0)));
        *x = 1;
    }
}
